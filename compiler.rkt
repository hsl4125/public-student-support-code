#lang racket
(require racket/set racket/stream)
(require racket/fixnum)
(require "interp-Lint.rkt")
(require "interp-Lvar.rkt")
(require "interp-Cvar.rkt")
(require "interp.rkt")
(require "type-check-Lvar.rkt")
(require "type-check-Cvar.rkt")
(require graph)
(require "graph-printing.rkt")
(require "priority_queue.rkt")
(require "utilities.rkt")
(provide (all-defined-out))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Lint examples
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; The following compiler pass is just a silly one that doesn't change
;; anything important, but is nevertheless an example of a pass. It
;; flips the arguments of +. -Jeremy
(define (flip-exp e)
  (match e
    [(Var x) e]
    [(Prim 'read '()) (Prim 'read '())]
    [(Prim '- (list e1)) (Prim '- (list (flip-exp e1)))]
    [(Prim '+ (list e1 e2)) (Prim '+ (list (flip-exp e2) (flip-exp e1)))]))

(define (flip-Lint e)
  (match e
    [(Program info e) (Program info (flip-exp e))]))


;; Next we have the partial evaluation pass described in the book.
(define (pe-neg r)
  (match r
    [(Int n) (Int (fx- 0 n))]
    [else (Prim '- (list r))]))

(define (pe-add r1 r2)
  (match* (r1 r2)
    [((Int n1) (Int n2)) (Int (fx+ n1 n2))]
    [(_ _) (Prim '+ (list r1 r2))]))

(define (pe-exp e)
  (match e
    [(Int n) (Int n)]
    [(Prim 'read '()) (Prim 'read '())]
    [(Prim '- (list e1)) (pe-neg (pe-exp e1))]
    [(Prim '+ (list e1 e2)) (pe-add (pe-exp e1) (pe-exp e2))]
    [(Prim '- (list e1 e2)) (pe-add (pe-exp e1) (pe-neg (pe-exp e2)))]
    ))

(define (pe-Lint p)
  (match p
    [(Program info e) (Program info (pe-exp e))]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Uniquify
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (uniquify-exp env)
  (lambda (e)
    (match e
      [(Var x)
       (Var (dict-ref env x))]
      [(Int n) (Int n)]
      [(Let x exp body)
       (let* ([new-x (gensym x)]
              [new-env (dict-set env x new-x)])
         (Let new-x ((uniquify-exp env) exp) ((uniquify-exp new-env) body)))]
      [(Prim op es)
       (Prim op (for/list ([e es]) ((uniquify-exp env) e)))])))

;; uniquify : Lvar -> Lvar
(define (uniquify p)
  (match p
    [(Program info e) (Program info ((uniquify-exp '()) e))]
    [_ (error "uniquify unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Remove Complex Operands
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; rco-atom : exp -> exp * (var * exp) list
(define (rco-atom e)
  (define new-tmp (gensym 'tmp))
  (match e
    [(Var x) (values (Var x) '())]
    [(Int n) (values (Int n) '())]
    [(Prim 'read '()) (values (Var new-tmp) (list (cons new-tmp (Prim 'read '()))))]
    [(Let x rhs body)
     (define new-rhs (rco-exp rhs))
     (define-values (new-body body-bindings) (rco-atom body))
     (values new-body (cons (cons x new-rhs) body-bindings))]
    [(Prim op es)
     (define-values (atoms bindings)
       (for/fold ([atoms '()] [bindings '()])
                 ([e es])
         (define-values (atom e-bindings) (rco-atom e))
         (values (append atoms (list atom))
                 (append bindings e-bindings))))
     (values (Var new-tmp) (append bindings (list (cons new-tmp (Prim op atoms)))))]
    )
  )

;; rco-exp : exp -> exp
(define (rco-exp e)
  (match e
    [(Var x) (Var x)]
    [(Int n) (Int n)]
    [(Prim 'read '()) (Prim 'read '())]
    [(Prim op es)
     (define-values (atoms bindings)
       (for/fold ([atoms '()] [bindings '()])
                 ([e es])
         (define-values (atom e-bindings) (rco-atom e))
         (values (append atoms (list atom))
                 (append bindings e-bindings))))
     (define (make-lets bindings body)
       (foldr (lambda (bindings body)
                (Let (car bindings) (cdr bindings) body))
              body
              bindings))
     (make-lets bindings (Prim op atoms))]
    [(Let x rhs body)
     (Let x (rco-exp rhs) (rco-exp body))]))

;; remove-complex-opera* : Lvar -> Lvar^mon
(define (remove-complex-opera* p)
  (match p
    [(Program info e) (Program info (rco-exp e))]
    [_ (error "remove-complex-opera* unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Explicate Control
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (explicate-tail e)
  (match e
    [(Let x rhs body)
     (explicate-assign rhs x (explicate-tail body))]
    [_ (Return e)]))

(define (explicate-assign e x cont)
  (match e
    [(Let y rhs body)
     (explicate-assign rhs y (explicate-assign body x cont))]
    [_ (Seq (Assign (Var x) e) cont)]))

;; explicate-control : Lvar^mon -> Cvar
(define (explicate-control p)
  (match p
    [(Program info e) (CProgram info
                                (list (cons 'start (explicate-tail e))))]
    [_ (error "explicate-control unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Select Instructions
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (select-instr-atm atm)
  (match atm
    [(Int n)
     (Imm n)]
    [(Var x)
     (Var x)]
    [_ (error "select-atm unhandled case" atm)]))

(define (select-instr-assign lhs rhs)
  (match rhs
    [(Int _)
     (list (Instr 'movq (list (select-instr-atm rhs) lhs)))]
    [(Var _)
     (list (Instr 'movq (list (select-instr-atm rhs) lhs)))]
    [(Prim 'read '())
     (list (Callq 'read_int 0)
           (Instr 'movq (list (Reg 'rax) lhs)))]
    [(Prim '- (list atm))
     (list (Instr 'movq (list (select-instr-atm atm) lhs))
           (Instr 'negq (list lhs)))]
    [(Prim '+ (list atm1 atm2))
     (list (Instr 'movq (list (select-instr-atm atm1) lhs))
           (Instr 'addq (list (select-instr-atm atm2) lhs)))]
    [(Prim '- (list atm1 atm2))
     (list (Instr 'movq (list (select-instr-atm atm1) lhs))
           (Instr 'subq (list (select-instr-atm atm2) lhs)))]
    [_ (error "select-instr-assign" rhs)]))

(define (select-instr-stmt stmt)
  (match stmt
    [(Assign (Var lhs) (Prim '+ (list atm1 (Var x2)))) #:when (equal? lhs x2)
     (list (Instr 'addq (list (select-instr-atm atm1) (Var lhs))))]
    [(Assign (Var lhs) (Prim '+ (list (Var x1) atm2))) #:when (equal? lhs x1)
     (list (Instr 'addq (list (select-instr-atm atm2) (Var lhs))))]
    [(Assign lhs rhs)
     (select-instr-assign lhs rhs)]
    [_ (error "select-instr-stmt" stmt)]))

(define (select-instr-tail tail)
  (match tail
    [(Seq stmt t*)
     (append (select-instr-stmt stmt) (select-instr-tail t*))]
    [(Return (Prim 'read '()))
     (list (Callq 'read_int 0)
           (Jmp 'conclusion))]
    [(Return e)
     (append (select-instr-assign (Reg 'rax) e)
             (list (Jmp 'conclusion)))]
    [_ (error "select-instr-tail unhandled case" tail)]))

;; select-instructions : Cvar -> x86var
(define (select-instructions p)
  (match p
    [(CProgram info (list (cons 'start e)))
     (X86Program info
                 (list (cons 'start
                             (Block '() (select-instr-tail e)))))]
    [_ (error "select-instructions unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Liveness Analysis
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (location arg)
  (match arg
    [(Var _)
     (set arg)]
    [(Reg _)
     (set arg)]
    [(Deref r _)
     (set (Reg r))]
    [_ (set)]))

(define (written-location arg)
  (match arg
    [(Var _)
     (set arg)]
    [(Reg _)
     (set arg)]
    [_ (set)]))

(define (offset-base-location arg)
  (match arg
    [(Deref r _)
     (set (Reg r))]
    [_ (set)]))

(define (R instr)
  (match instr
    [(Instr 'addq (list src dst))
     (set-union (location src) (location dst))]
    [(Instr 'subq (list src dst))
     (set-union (location src) (location dst))]
    [(Instr 'negq (list dst))
     (location dst)]
    [(Instr 'movq (list src dst))
     (set-union (location src) (offset-base-location dst))]
    [(Instr 'pushq (list src))
     (set-union (set (Reg 'rsp) (location src)))]
    [(Instr 'popq (list dst))
     (set-union (set (Reg 'rsp) (offset-base-location dst)))]
    [(Callq _ n)
     (define arg-passed-reg (list (Reg 'rdi) (Reg 'rsi) (Reg 'rdx) (Reg 'rcx) (Reg 'r8) (Reg 'r9)))
     (list->set (take arg-passed-reg n))]
    [(Retq)
     (set (Reg 'rsp))]
    ;;[(Jmp 'conclusion)
    ;; (set (Reg 'rax) (Reg 'rsp))]
    [_ (set)]))

(define (W instr)
  (match instr
    [(Instr 'addq (list _ dst))
     (written-location dst)]
    [(Instr 'subq (list _ dst))
     (written-location dst)]
    [(Instr 'negq (list dst))
     (written-location dst)]
    [(Instr 'movq (list _ dst))
     (written-location dst)]
    [(Instr 'pushq (list _))
     (set (Reg 'rsp))]
    [(Instr 'popq (list dst))
     (set-union (set (Reg 'rsp)) (written-location dst))]
    [(Callq _ _)
     (set (Reg 'rax) (Reg 'rcx) (Reg 'rdx) (Reg 'rsi) (Reg 'rdi) (Reg 'r8) (Reg 'r9) (Reg 'r10) (Reg 'r11))]
    [(Retq)
     (set (Reg 'rsp))]
    ;;[(Jmp 'conclusion)
    ;; (set)]
    [_ (set)]))

#|
(define (live-after instrs)
  (define (trans-f instr acc)
    (cons (set-union (set-subtract (car acc) (W instr)) (R instr)) acc))
  (foldr trans-f (list (set)) instrs)
  )
  |#

(define (live-after instrs live-exit)
  (define-values (_ after-sets)
    (for/foldr ([live live-exit]
                [after-sets '()])
               ([instr (in-list instrs)])
      (values (set-union (set-subtract live (W instr))
                         (R instr))
              (cons live after-sets))))
  after-sets)

(define (uncover-live p)
  (match p
    [(X86Program info (list (cons 'start (Block block-info instrs))))
     (define conclusion-set (set (Reg 'rax) (Reg 'rsp)))
     (define new-block-info
       (dict-set block-info
                 'live-after
                 (live-after instrs conclusion-set)))
     (X86Program info
                 (list (cons 'start
                             (Block new-block-info instrs))))]
    [_ (error "uncover-live unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Build Interference
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (init-vertices instrs live-after)
  (define graph (undirected-graph '()))
  (define (add-vertex-if-absent! vertex)
    (unless (has-vertex? graph vertex)
      (add-vertex! graph vertex)))

  (for* ([lafter (in-list live-after)]
         [v (in-set lafter)])
    (add-vertex-if-absent! v))

  (for ([instr (in-list instrs)])
    (for ([v (in-set (set-union (R instr) (W instr)))])
      (add-vertex-if-absent! v)))
  graph)

(define (build-interference-graph instrs live-after)
  (define graph (init-vertices instrs live-after))
  (for ([instr (in-list instrs)]
        [lafter (in-list live-after)])
    (match instr
      ;; 1. If instruction Ik is a move instruction of the form movq s, d,
      ;; then for every v ∈ Lafter (k) ,if v ̸= d and v ̸= s ,add the edge (d ,v).
      [(Instr 'movq (list src dst))
       (for ([v (in-set lafter)])
         (when (and (not (equal? v src))
                    (not (equal? v dst)))
           (add-edge! graph dst v)))]
      ;; 2. For any other instruction Ik, for every d ∈ W(k) and every v ∈ Lafter(k),
      ;; if v ̸= d, add the edge (d ,v)
      [_
       (define w (W instr))
       (for* ([d (in-set w)]
              [v (in-set lafter)])
         (when (not (equal? d v))
           (add-edge! graph d v)))]))
  graph)

(define (build-interference p)
  (match p
    [(X86Program info (list (cons 'start (Block block-info instrs))))
     (define interference-graph (build-interference-graph instrs (dict-ref block-info 'live-after)))
     ;;(print-graph interference-graph)
     (define new-info
       (dict-set info 'conflicts interference-graph))
     (X86Program new-info (list (cons 'start (Block block-info instrs))))]
    [_ (error "build-interference unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Allocate Registers
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (graph-color conflicts)
  (struct color-entry (key color adjacents) #:transparent)
  (define (color-entry<=? a b)
    (<= (- (set-count (color-entry-adjacents a))) (- (set-count (color-entry-adjacents b)))))
  (define pq (make-pqueue color-entry<=?))
  (define handles (make-hash))
  (define (set-color! v color)
    (define handle (hash-ref handles v))
    (define entry (node-key handle))
    (set-node-key!
      handle
      (color-entry v color (color-entry-adjacents entry))))

  (define (update-adjacents! conflicts v color)
    (for ([neighbor (in-list (get-neighbors conflicts v))])
      (define neighbor-handle (hash-ref handles neighbor))
      (define neighbor-entry (node-key neighbor-handle))
      (define adjacents (color-entry-adjacents neighbor-entry))
      (set-node-key!
        neighbor-handle
        (color-entry neighbor
                     (color-entry-color neighbor-entry)
                     (set-add adjacents color)))
      (pqueue-decrease-key! pq neighbor-handle)))

  (define (init-pq conflicts)
    (for ([v (in-list (get-vertices conflicts))])
      (define init-entry (color-entry v #f (set)))
      (hash-set! handles v (pqueue-push! pq init-entry)))

    (for ([v (in-list (get-vertices conflicts))] #:when (Reg? v))
      (match-define (Reg r) v)
      (define color (register->color r))
      (set-color! v color)
      (update-adjacents! conflicts v color)))

  (define (calc-color adjacents)
    (define (iter i)
      (if (set-member? adjacents i)
          (iter (+ 1 i))
          i))
    (iter 0))

  (define (trans-colors c)
    (if (< c (num-registers-for-alloc))
        (Reg (color->register c))
        (Deref 'rbp (* -8 (- c (sub1 (num-registers-for-alloc)))))))

  (define colors (make-hash))
  (init-pq conflicts)
  (let loop ()
    (unless (zero? (pqueue-count pq))
      (define w (pqueue-pop! pq))
      (match w
        [(color-entry (Var x) #f adjacents)
         (define color (calc-color adjacents))
         (update-adjacents! conflicts (Var x) color)
         (hash-set! colors (Var x) (trans-colors color))]
        [_ (void)])
      (loop)))
  colors)

;; allocate-registers : x86var -> x86var
(define (allocate-registers p)
  (match p
    [(X86Program info
                 (list (cons 'start
                             (Block block-info instrs))))
     (define locals-types (dict-ref info 'locals-types))
     (define conflicts (dict-ref info 'conflicts))
     (define colors (graph-color conflicts))

     (unless (= (dict-count locals-types)
                (dict-count colors))
       (error "locals-types and colors have different counts"))

     (define-values (spills used_callee)
       (for/fold ([spills (set)] [used_callee (set)])
                 ([(_ loc) (in-hash colors)])
         (match loc
           [(Deref _ _)
            (values (set-add spills loc) used_callee)]
           [(Reg r) #:when (set-member? callee-save r)
            (values spills (set-add used_callee loc))]
           [_ (values spills used_callee)])))
     (define info^ (dict-set info 'used_callee (set->list used_callee)))

     ;; A = align (8S + 8C) − 8C
     (define 8S (* 8 (set-count spills)))
     (define 8C (* 8 (set-count used_callee)))
     (define stack-space (- (align (+ 8S 8C) 16) 8C))
     (define new-info (dict-set info^ 'stack-space stack-space))

     (define (replace-var arg)
       (match arg
         [(Var x)
          (match (dict-ref colors (Var x))
            ;; Spill slots must sit below the saved callee-saved registers
            ;; (they occupy -8..-8C(%rbp)), so shift the graph-color offsets
            ;; (which start at -8) down by 8C.
            [(Deref r n) (Deref r (- n 8C))]
            [loc loc])]
         [_ arg]))
     (define new-instrs
       (for/list ([instr instrs])
         (match instr
           [(Instr name args)
            (Instr name (map replace-var args))]
           [_ instr])))

     (X86Program new-info
                 (list (cons 'start
                             (Block block-info new-instrs))))]
    [_ (error "allocate-registers unhandled case" p)])
  )

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Patch Instructions
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; patch-instructions : x86var -> x86int
(define (patch-instructions p)
  (match p
    [(X86Program info
                 (list (cons 'start
                             (Block block-info instrs))))
     (define INT32-MAX (- (expt 2 31) 1))
     (define INT32-MIN (expt -2 31))
     (define patch-all
       (append-map
         (lambda (instr)
           (match instr
             [(Instr 'movq (list src dst)) #:when (equal? src dst)
              '()]
             ;; op: movq, addq, subq
             [(Instr op (list (Deref 'rbp offset1) (Deref 'rbp offset2)))
              #:when (memq op '(movq addq subq))
              (list (Instr 'movq (list (Deref 'rbp offset1) (Reg 'rax)))
                    (Instr op (list (Reg 'rax) (Deref 'rbp offset2))))]
             [(Instr op (list (Imm n) (Deref 'rbp offset)))
              #:when (and (memq op '(movq addq subq))
                          (or (< n INT32-MIN) (> n INT32-MAX)))
              (list (Instr 'movq (list (Imm n) (Reg 'rax)))
                    (Instr op (list (Reg 'rax) (Deref 'rbp offset))))]
             ;; Do not use rax as scratch: r may be %rax itself (e.g. (+ (read) big-imm)),
             ;; which would become movq $n,%rax; addq %rax,%rax. r11 is not one of the
             ;; allocatable registers, and the movq/addq pair is adjacent (no call),
             ;; so r11 is safe.
             [(Instr op (list (Imm n) (Reg r)))
              #:when (and (memq op '(addq subq))
                          (or (< n INT32-MIN) (> n INT32-MAX)))
              (list (Instr 'movq (list (Imm n) (Reg 'r11)))
                    (Instr op (list (Reg 'r11) (Reg r))))]
             [_ (list instr)]))
         instrs))

     (X86Program info
                 (list (cons 'start
                             (Block block-info patch-all))))]
    [_ (error "patch-instructions unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Prelude and Conclusion
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; prelude-and-conclusion : x86int -> x86int
(define (prelude-and-conclusion p)
  (match p
    [(X86Program info
                 (list (cons 'start start-block)))
     (define stack-space (dict-ref info 'stack-space))
     (define used_callee (dict-ref info 'used_callee))

     (define save-callee
       (map (lambda (reg) (Instr 'pushq (list reg)))
            used_callee))
     (define restore-callee
       (map (lambda (reg) (Instr 'popq (list reg)))
            (reverse used_callee)))

     (define prelude
       (Block '()
              (append (list (Instr 'pushq (list (Reg 'rbp)))
                            (Instr 'movq (list (Reg 'rsp) (Reg 'rbp))))
                      save-callee
                      (list (Instr 'subq (list (Imm stack-space) (Reg 'rsp)))
                            (Jmp 'start)))))
     (define conclusion
       (Block '()
              (append (list (Instr 'addq (list (Imm stack-space) (Reg 'rsp))))
                      restore-callee
                      (list (Instr 'popq (list (Reg 'rbp)))
                            (Retq)
                            ))))
     (X86Program info
                 (list (cons 'start start-block)
                       (cons 'main prelude)
                       (cons 'conclusion conclusion)))]
    [_ (error "prelude-and-conclusion unhandled case" p)]))

;; Define the compiler passes to be used by interp-tests and the grader
;; Note that your compiler file (the file that defines the passes)
;; must be named "compiler.rkt"
(define compiler-passes
  `(
    ;; Uncomment the following passes as you finish them.
    ("uniquify" ,uniquify ,interp_Lvar ,type-check-Lvar)
    ("remove complex opera*" ,remove-complex-opera* ,interp_Lvar ,type-check-Lvar)
    ("explicate control" ,explicate-control ,interp-Cvar ,type-check-Cvar)
    ("instruction selection" ,select-instructions ,interp-pseudo-x86-0)
    ("uncover live" ,uncover-live ,interp-x86-0)
    ("build interference" ,build-interference ,interp-x86-0)
    ("allocate registers" ,allocate-registers ,interp-x86-0)
    ("patch instructions" ,patch-instructions ,interp-x86-0)
    ("prelude-and-conclusion" ,prelude-and-conclusion ,interp-x86-0)
    ))
