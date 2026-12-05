#lang racket
(require racket/set racket/stream)
(require racket/fixnum)
(require "interp-Lint.rkt")
(require "interp-Lvar.rkt")
(require "interp-Cvar.rkt")
(require "interp.rkt")
(require "type-check-Lvar.rkt")
(require "type-check-Cvar.rkt")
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
    [(Var x)
     (Return (Var x))]
    [(Int n)
     (Return (Int n))]
    [(Let x rhs body)
     (explicate-assign rhs x (explicate-tail body))]
    [(Prim op es)
     (Return (Prim op es))]
    [_ (error "explicate_tail unhandled case" e)]))

(define (explicate-assign e x cont)
  (match e
    [(Var x^)
     (Seq (Assign (Var x) (Var x^)) cont)]
    [(Int n)
     (Seq (Assign (Var x) (Int n)) cont)]
    [(Let y rhs body)
     (explicate-assign rhs y (explicate-assign body x cont))]
    [(Prim op es)
     (Seq (Assign (Var x) (Prim op es)) cont)]
    [_ (error "explicate-assign unhandled case" e)]))

;; explicate-control : Lvar^mon -> Cvar
(define (explicate-control p)
  (match p
    [(Program info e) (CProgram info
                                (list (cons 'start (explicate-tail e))))]
    [_ (error "explicate-control unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Select Instructions
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (select-atm atm)
  (match atm
    [(Int n)
     (Imm n)]
    [(Var x)
     (Var x)]
    [_ (error "select-atm unhandled case" atm)]))

(define (select-stmt stmt)
  (match stmt
    [(Assign (Var dst) (Int n))
     (list (Instr 'movq (list (Imm n) (Var dst))))]
    [(Assign (Var dst) (Var src))
     (list (Instr 'movq (list (Var src) (Var dst))))]
    [(Assign (Var dst) (Prim 'read '()))
     (list (Callq 'read_int 0)
           (Instr 'movq (list (Reg 'rax) (Var dst))))]
    [(Assign (Var dst) (Prim '- (list atm)))
     (list (Instr 'movq (list (select-atm atm) (Var dst)))
           (Instr 'negq (list (Var dst))))]
    [(Assign (Var dst) (Prim '+ (list atm (Var x)))) #:when (equal? dst x)
     (list (Instr 'addq (list (select-atm atm) (Var dst))))]
    [(Assign (Var dst) (Prim '+ (list atm1 atm2)))
     (list (Instr 'movq (list (select-atm atm1) (Var dst)))
           (Instr 'addq (list (select-atm atm2) (Var dst))))]
    [(Assign (Var dst) (Prim '- (list atm1 atm2)))
     (list (Instr 'movq (list (select-atm atm1) (Reg 'rax)))
           (Instr 'subq (list (select-atm atm2) (Reg 'rax)))
           (Instr 'movq (list (Reg 'rax) (Var dst))))]
    [_ (error "select-stmt unhandled case" stmt)]))

(define (select-tail tail)
  (define JmpConclusion
    (Jmp 'conclusion))
  (match tail
    [(Return (Int n))
     (list (Instr 'movq (list (Imm n) (Reg 'rax)))
           JmpConclusion)]
    [(Return (Var x))
     (list (Instr 'movq (list (Var x) (Reg 'rax)))
           JmpConclusion)]
    [(Return (Prim 'read '()))
     (list (Callq 'read_int 0)
           JmpConclusion)]
    [(Return (Prim '- (list atm)))
     (list (Instr 'movq (list (select-atm atm) (Reg 'rax)))
           (Instr 'negq (list (Reg 'rax)))
           JmpConclusion)]
    [(Return (Prim '+ (list atm1 atm2)))
     (list (Instr 'movq (list (select-atm atm1) (Reg 'rax)))
           (Instr 'addq (list (select-atm atm2) (Reg 'rax)))
           JmpConclusion)]
    [(Return (Prim '- (list atm1 atm2)))
     (list (Instr 'movq (list (select-atm atm1) (Reg 'rax)))
           (Instr 'subq (list (select-atm atm2) (Reg 'rax)))
           JmpConclusion)]
    [(Seq stmt tail^)
     (append (select-stmt stmt) (select-tail tail^))]
    [_ (error "select-tail unhandled case" tail)]))

;; select-instructions : Cvar -> x86var
(define (select-instructions p)
  (match p
    [(CProgram info (list (cons 'start e)))
     (X86Program info
                 (list (cons 'start
                             (Block '() (select-tail e)))))]
    [_ (error "select-instructions unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Assign Homes
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; assign-homes : x86var -> x86var
(define (assign-homes p)
  (match p
    [(X86Program info
                 (list (cons 'start
                             (Block '() instrs))))
     (define locals-types (dict-ref info 'locals-types))
     (define locals-count (dict-count locals-types))
     (define locals-stack (for/list ([x (in-dict-keys locals-types)] [i (in-range locals-count)])
                            (define offset (* -8 (+ 1 i)))
                            (cons x (Deref 'rbp offset))))
     (define (round-up-16 n) (* 16 (ceiling (/ n 16))))
     (define new-info (dict-set info 'stack-space (round-up-16 (* 8 locals-count))))
     (define (replace-var arg)
       (match arg
         [(Var x) (dict-ref locals-stack x)]
         [_ arg]))
     (define new-instrs
       (for/list ([instr instrs])
         (match instr
           [(Instr name args)
            (Instr name (map replace-var args))]
           [_ instr])))
     (X86Program new-info
                 (list (cons 'start
                             (Block '() new-instrs))))]
    [_ (error "assign-homes unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Patch Instructions
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; patch-instructions : x86var -> x86int
(define (patch-instructions p)
  (match p
    [(X86Program info
                 (list (cons 'start
                             (Block '() instrs))))
     (define INT32-MAX (- (expt 2 31) 1))
     (define INT32-MIN (expt -2 31))
     (define patch-all
       (append-map
         (lambda (instr)
           (match instr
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
             [_ (list instr)]))
         instrs))

     (X86Program info
                 (list (cons 'start
                             (Block '() patch-all))))]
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
     (define prelude
       (Block '()
              (list (Instr 'pushq (list (Reg 'rbp)))
                    (Instr 'movq (list (Reg 'rsp) (Reg 'rbp)))
                    (Instr 'subq (list (Imm stack-space) (Reg 'rsp)))
                    (Jmp 'start))))
     (define conclusion
       (Block '()
              (list (Instr 'addq (list (Imm stack-space) (Reg 'rsp)))
                    (Instr 'popq (list (Reg 'rbp)))
                    (Retq)
                    )))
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
    ("assign homes" ,assign-homes ,interp-x86-0)
    ("patch instructions" ,patch-instructions ,interp-x86-0)
    ("prelude-and-conclusion" ,prelude-and-conclusion ,interp-x86-0)
    ))
