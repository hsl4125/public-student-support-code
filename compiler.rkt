#lang racket
(require racket/set racket/stream)
(require racket/fixnum)
(require "interp-Lvecof.rkt")
(require "interp-Lvecof-prime.rkt")
(require "interp-Cvecof.rkt")
(require "interp.rkt")
(require "type-check-Lvecof.rkt")
(require "type-check-Cvecof.rkt")
(require graph)
(require "graph-printing.rkt")
(require "multigraph.rkt")
(require "utilities.rkt")
(require (prefix-in runtime-config: "runtime-config.rkt"))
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
;; Desugar Struct (trans to vector)
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (desugar-struct-exp e ctors accessors setters)
  (define (recur x)
    (desugar-struct-exp x ctors accessors setters))

  (match e
    [(Var _) e]
    [(Int _) e]
    [(Bool _) e]
    [(Void) e]
    [(Let x rhs body)
     (Let x (recur rhs) (recur body))]
    [(If cnd thn els)
     (If (recur cnd) (recur thn) (recur els))]
    [(Prim op es)
     (Prim op (map recur es))]
    [(SetBang x rhs)
     (SetBang x (recur rhs))]
    [(Begin es body)
     (Begin (map recur es) (recur body))]
    [(WhileLoop cnd body)
     (WhileLoop (recur cnd) (recur body))]
    [(Apply (Var x) args)
     (define args^ (map recur args))
     (cond
       [(hash-has-key? ctors x)
        (Prim 'vector args^)]
       [(hash-has-key? accessors x)
        (define idx (hash-ref accessors x))
        (Prim 'vector-ref (list (car args^) (Int idx)))]
       [(hash-has-key? setters x)
        (define idx (hash-ref setters x))
        (Prim 'vector-set! (list (car args^) (Int idx) (cadr args^)))]
       [else
        (error 'struct-to-vector "unknown struct operation ~a" e)])]
    [_ (error 'struct-to-vector "unhandled expression ~a" e)]))

(define (build-struct-tables defs)
  (define constructor (make-hash))
  (define accessors (make-hash))
  (define setters (make-hash))

  (for ([d (in-list defs)])
    (match d
      [(StructDef name fields)
       (define parsed
         (for/list ([f fields] [i (in-naturals)])
           (match f
             [`(,fname : ,ftype)
              (list fname ftype i)]
             [_ (error 'build-struct-tables "bad field ~a" f)])))

       (hash-set! constructor name parsed)

       (for ([entry parsed])
         (match-define (list fname _ftype idx) entry)
         (hash-set! accessors
                    (string->symbol (format "~a-~a" name fname))
                    idx)

         (hash-set! setters
                    (string->symbol (format "set-~a-~a!" name fname))
                    idx))]
      [_
       (error 'build-struct-tables "unexpected definition ~a" d)]))
  (values constructor accessors setters))

(define (desugar-struct p)
  (match p
    [(ProgramDefsExp info defs body)
     (define-values (ctors accessors setters)
       (build-struct-tables defs))
     (Program info (desugar-struct-exp body ctors accessors setters))]
    [(Program _info _body)
     p]
    [_
     (error "desugar-struct unhandled case ~a" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Shrink
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (shrink-exp e)
  (match e
    [(Var x) (Var x)]
    [(Int n) (Int n)]
    [(Bool b) (Bool b)]
    [(Let x rhs body)
     (Let x (shrink-exp rhs) (shrink-exp body))]
    [(If cnd thn els)
     (If (shrink-exp cnd) (shrink-exp thn) (shrink-exp els))]
    [(Prim 'and (list e1 e2))
     (If (shrink-exp e1) (shrink-exp e2) (Bool #f))]
    [(Prim 'or (list e1 e2))
     (If (shrink-exp e1) (Bool #t) (shrink-exp e2))]
    [(Prim op es)
     (Prim op (map shrink-exp es))]
    [(SetBang x rhs)
     (SetBang x (shrink-exp rhs))]
    [(Begin es body)
     (Begin (map shrink-exp es) (shrink-exp body))]
    [(WhileLoop cnd body)
     (WhileLoop (shrink-exp cnd) (shrink-exp body))]
    [(Void) (Void)]
    [_ (error "shrink-exp unhandled case ~a" e)]))

;; shrink : Ltup -> Ltup
(define (shrink p)
  (match p
    [(Program info e) (Program info (shrink-exp e))]
    [_ (error "shrink-exp unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Uniquify
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (uniquify-exp env)
  (lambda (e)
    (define recur (uniquify-exp env))
    (match e
      [(Var x)
       (Var (dict-ref env x))]
      [(Int n) (Int n)]
      [(Bool b) (Bool b)]
      [(Let x exp body)
       (let* ([new-x (gensym x)]
              [new-env (dict-set env x new-x)])
         (Let new-x (recur exp) ((uniquify-exp new-env) body)))]
      [(Prim op es)
       (Prim op (for/list ([e es]) (recur e)))]
      [(If cnd thn els)
       (If (recur cnd) (recur thn) (recur els))]
      [(SetBang x rhs)
       (SetBang (dict-ref env x) (recur rhs))]
      [(Begin es body)
       (Begin (map recur es) (recur body))]
      [(WhileLoop cnd body)
       (WhileLoop (recur cnd) (recur body))]
      [(Void) (Void)]
      [_ (error "uniquify-exp unhandled case ~a" e)])))

;; uniquify : Ltup -> Ltup
(define (uniquify p)
  (match p
    [(Program info e) (Program info ((uniquify-exp '()) e))]
    [_ (error "uniquify unhandled case ~a" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; resolve
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (resolve-exp e)
  (match e
    [(Var x) (Var x)]
    [(Int n) (Int n)]
    [(Bool b) (Bool b)]
    [(Void) (Void)]
    [(Let x rhs body)
     (Let x (resolve-exp rhs) (resolve-exp body))]
    [(If cnd thn els)
     (If (resolve-exp cnd) (resolve-exp thn) (resolve-exp els))]
    [(Prim 'vector-ref (list (HasType e1 `(Vectorof ,elt-type)) e2))
     (Prim 'vectorof-ref
           (list (HasType (resolve-exp e1) `(Vectorof ,elt-type))
                 (resolve-exp e2)))]
    [(Prim 'vector-length (list (HasType e1 `(Vectorof ,elt-type))))
     (Prim 'vectorof-length
           (list (HasType (resolve-exp e1) `(Vectorof ,elt-type))))]
    [(Prim 'vector-set! (list (HasType e1 `(Vectorof ,elt-type)) e2 e3))
     (Prim 'vectorof-set!
           (list (HasType (resolve-exp e1) `(Vectorof ,elt-type))
                 (resolve-exp e2)
                 (resolve-exp e3)))]
    [(Prim op es)
     (Prim op (map resolve-exp es))]
    [(SetBang x rhs)
     (SetBang x (resolve-exp rhs))]
    [(Begin es body)
     (Begin (map resolve-exp es) (resolve-exp body))]
    [(WhileLoop cnd body)
     (WhileLoop (resolve-exp cnd) (resolve-exp body))]
    [(HasType e type)
     (HasType (resolve-exp e) type)]
    [_ (error "resolve-exp unhandled case ~a" e)]))

(define (resolve p)
  (match p
    [(Program info e)
     (Program info (resolve-exp e))]
    [_ (error "resolve unhandled case ~a" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Bounds Checking
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (check-bounds-exp e)
  (define (exit-expr)
    (Prim 'exit '()))
  (define a (gensym 'array))
  (define i (gensym 'idx))

  (match e
    [(Var x) (Var x)]
    [(Int n) (Int n)]
    [(Bool b) (Bool b)]
    [(Void) (Void)]
    [(Let x rhs body)
     (Let x (check-bounds-exp rhs)
          (check-bounds-exp body))]
    [(If cnd thn els)
     (If (check-bounds-exp cnd)
         (check-bounds-exp thn)
         (check-bounds-exp els))]
    [(Prim 'vectorof-ref (list array idx))
     (Let a (check-bounds-exp array)
          (Let i (check-bounds-exp idx)
               (If (Prim '< (list (Var i) (Int 0)))
                   (exit-expr)
                   (If (Prim '>= (list (Var i)
                                       (Prim 'vectorof-length (list (Var a)))))
                       (exit-expr)
                       (Prim 'vectorof-ref (list (Var a) (Var i)))))))]
    [(Prim 'vectorof-set! (list array idx val))
     (define v (gensym 'val))
     (Let a (check-bounds-exp array)
          (Let i (check-bounds-exp idx)
               (Let v (check-bounds-exp val)
                    (If (Prim '< (list (Var i) (Int 0)))
                        (exit-expr)
                        (If (Prim '>= (list (Var i)
                                            (Prim 'vectorof-length (list (Var a)))))
                            (exit-expr)
                            (Prim 'vectorof-set!
                                  (list (Var a) (Var i) (Var v))))))))]
    [(Prim op es)
     (Prim op (map check-bounds-exp es))]
    [(SetBang x rhs)
     (SetBang x (check-bounds-exp rhs))]
    [(Begin es body)
     (Begin (map check-bounds-exp es) (check-bounds-exp body))]
    [(WhileLoop cnd body)
     (WhileLoop (check-bounds-exp cnd) (check-bounds-exp body))]
    [(HasType e type)
     (HasType (check-bounds-exp e) type)]
    [_ (error "check-bounds-exp unhandled case ~a" e)]))

(define (check-bounds p)
  (match p
    [(Program info e)
     (Program info (check-bounds-exp e))]
    [_ (error "check-bounds-exp unhandled case ~a" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Expose Allocation
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (check-heap-size bytes-exp)
  ;(define bytes-exp (if (number? bytes) (Int bytes) bytes))
  (Prim '<
        (list (Prim '+ (list (GlobalValue 'free_ptr)
                             bytes-exp))
              (GlobalValue 'fromspace_end))))

(define (let-chain bindings body)
  (match bindings
    ['() body]
    [(cons binding rest)
     (Let (car binding)
          (cdr binding)
          (let-chain rest body))]))

(define (expose-alloc-vector es type)
  (define len (length es))
  (define bytes (+ 8 (* len 8)))
  (define bytes-exp (Int bytes))
  (define init-bindings
    (for/list ([e (in-list es)])
      (cons (gensym 'vecinit)
            (expose-alloc-exp e))))
  (define v (gensym 'alloc-vec))
  (define init-sets
    (for/list ([binding (in-list init-bindings)]
               [i (in-naturals)])
      (cons (gensym 'vecset)
            (Prim 'vector-set!
                  (list (Var v)
                        (Int i)
                        (Var (car binding)))))))
  (define allocate-and-init
    (Let v
         (Allocate len type)
         (let-chain init-sets (Var v))))
  (define check-heap-and-collect
    (Let (gensym 'collect)
         (If (check-heap-size bytes-exp)
             (Void)
             (Collect bytes-exp))
         allocate-and-init))
  (let-chain init-bindings check-heap-and-collect))

(define (expose-alloc-array len-e init-e type)
  (define len^ (expose-alloc-exp len-e))
  (define init^ (expose-alloc-exp init-e))
  (define len-x (gensym 'arrlen))
  (define init-x (gensym 'arrinit))
  (define i (gensym 'arri))
  (define v (gensym 'arr))
  (define bytes-exp
    (Prim '+
          (list (Int 8)
                (Prim '* (list (Int 8) (Var len-x))))))
  (define init-loop
    (WhileLoop
      (Prim '< (list (Var i) (Var len-x)))
      (Begin
        (list (Prim 'vectorof-set!
                    (list (Var v) (Var i) (Var init-x)))
              (SetBang i (Prim '+ (list (Var i) (Int 1)))))
        (Void))))
  (define allocate-and-init
    (Let v (AllocateArray (Var len-x) type)
         (Let i (Int 0)
              (Begin (list init-loop) (Var v)))))
  (define check-and-alloc
    (Let (gensym 'collect)
         (If (check-heap-size bytes-exp)
             (Void)
             (Collect bytes-exp))
         allocate-and-init))
  (let-chain (list (cons len-x len^)
                   (cons init-x init^))
             check-and-alloc))

(define (expose-alloc-exp e)
  (match e
    [(Var x) (Var x)]
    [(Int n) (Int n)]
    [(Bool b) (Bool b)]
    [(Void) (Void)]
    [(GetBang x) (GetBang x)]
    [(Let x exp body)
     (Let x (expose-alloc-exp exp)
          (expose-alloc-exp body))]
    [(If cnd thn els)
     (If (expose-alloc-exp cnd)
         (expose-alloc-exp thn)
         (expose-alloc-exp els))]
    [(SetBang x rhs)
     (SetBang x (expose-alloc-exp rhs))]
    [(Begin es body)
     (Begin (map expose-alloc-exp es)
            (expose-alloc-exp body))]
    [(WhileLoop cnd body)
     (WhileLoop (expose-alloc-exp cnd)
                (expose-alloc-exp body))]
    [(HasType (Prim 'vector es) type)
     (expose-alloc-vector es type)]
    [(HasType (Prim 'make-vector (list len-e init-e)) type)
     (expose-alloc-array len-e init-e type)]
    [(Prim op es)
     (Prim op (map expose-alloc-exp es))]
    [_ (error "expose-allocation-exp unhandled case ~a" e)]))

;; expose-allocation : Larray -> Lalloc
(define (expose-allocation p)
  (match p
    [(Program info e)
     (Program info (expose-alloc-exp e))]
    [_ (error "expose-allocation unhandled case ~a" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Uncover Get
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; record SetBang
(define (collect-set! e)
  (match e
    [(Var _x) (set)]
    [(Int _n) (set)]
    [(Bool _b) (set)]
    [(Let _x rhs body)
     (set-union (collect-set! rhs) (collect-set! body))]
    [(Prim _op es)
     (for/fold ([s (set)])
               ([e es])
       (set-union s (collect-set! e)))]
    [(If cnd thn els)
     (set-union (collect-set! cnd) (collect-set! thn) (collect-set! els))]
    [(SetBang x rhs)
     (set-union (set x) (collect-set! rhs))]
    [(Begin es body)
     (define exp-s
       (for/fold ([s (set)])
                 ([e es])
         (set-union s (collect-set! e))))
     (set-union exp-s (collect-set! body))]
    [(WhileLoop cnd body)
     (set-union (collect-set! cnd) (collect-set! body))]
    [(Collect _size) (set)]
    [(Allocate _size _type) (set)]
    [(AllocateArray _len-e _type) (set)]
    [(GlobalValue _name) (set)]
    [(Void) (set)]
    [_ (error "collect-set! unhandled case ~a" e)]))

;; generate (GetBang x)
(define ((uncover-get!-exp set!-vars) e)
  (define recur (uncover-get!-exp set!-vars))
  (match e
    [(Var x)
     (if (set-member? set!-vars x)
         (GetBang x)
         (Var x))]
    [(Int n) (Int n)]
    [(Bool b) (Bool b)]
    [(Let x exp body)
     (Let x (recur exp) (recur body))]
    [(Prim op es)
     (Prim op (map recur es))]
    [(If cnd thn els)
     (If (recur cnd) (recur thn) (recur els))]
    [(GetBang x) (GetBang x)]
    [(SetBang x rhs)
     (SetBang x (recur rhs))]
    [(Begin es body)
     (Begin (map recur es) (recur body))]
    [(WhileLoop cnd body)
     (WhileLoop (recur cnd) (recur body))]
    [(Collect size) (Collect size)]
    [(Allocate size type) (Allocate size type)]
    [(AllocateArray len-e type) (AllocateArray len-e type)]
    [(GlobalValue name) (GlobalValue name)]
    [(Void) (Void)]
    [_ (error "uncover-get!-exp unhandled case ~a" e)]))

;; uncover_get! : Lalloc -> Lalloc
(define (uncover-get! p)
  (match p
    [(Program info e)
     (define set!-vars (collect-set! e))
     (Program info ((uncover-get!-exp set!-vars) e))]
    [_ (error "uncover_get! unhandled case ~a" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Remove Complex Operands
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; rco-atom : exp -> exp * (var * exp) list
(define (rco-atom e)
  (define new-tmp (gensym 'tmp))
  (match e
    [(Var x) (values (Var x) '())]
    [(Int n) (values (Int n) '())]
    [(Bool b) (values (Bool b) '())]
    [(Void) (values (Void) '())]
    [(Prim 'read '()) (values (Var new-tmp) (list (cons new-tmp (Prim 'read '()))))]
    [(Allocate size type)
     (values (Var new-tmp)
             (list (cons new-tmp (Allocate size type))))]
    [(AllocateArray len-e type)
     (define-values (len-atom len-bindings) (rco-atom len-e))
     (values (Var new-tmp)
             (append len-bindings
                     (list (cons new-tmp
                                 (AllocateArray len-atom type)))))]
    [(GlobalValue x)
     (values (Var new-tmp)
             (list (cons new-tmp (GlobalValue x))))]
    [(Collect size)
     (define-values (size-atom size-bindings) (rco-atom size))
     (define tmp (gensym 'collect))
     (values (Var tmp)
             (append size-bindings (list (cons tmp (Collect size-atom)))))]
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
    [(If cnd thn els)
     (values (Var new-tmp)
             (list (cons new-tmp (If (rco-exp cnd) (rco-exp thn) (rco-exp els)))))]
    [(GetBang x)
     (values (Var new-tmp)
             (list (cons new-tmp (GetBang x))))]
    [(SetBang x rhs)
     (values (Var new-tmp)
             (list (cons new-tmp (SetBang x (rco-exp rhs)))))]
    [(Begin es body)
     (values (Var new-tmp)
             (list (cons new-tmp (Begin (map rco-exp es) (rco-exp body)))))]
    [(WhileLoop cnd body)
     (values (Var new-tmp)
             (list (cons new-tmp (WhileLoop (rco-exp cnd) (rco-exp body)))))]

    [_ (error "rco-atom unhandled case" e)])
  )

;; rco-exp : exp -> exp
(define (rco-exp e)
  (match e
    [(Var x) (Var x)]
    [(Int n) (Int n)]
    [(Bool b) (Bool b)]
    [(Void) (Void)]
    [(Prim 'read '()) (Prim 'read '())]
    [(Allocate size type)
     (Allocate size type)]
    [(AllocateArray len-e type)
     (define-values (len-atom len-bindings) (rco-atom len-e))
     (let-chain len-bindings (AllocateArray len-atom type))]
    [(GlobalValue x)
     (GlobalValue x)]
    [(Collect size)
     (define-values (size-atom size-bindings) (rco-atom size))
     (let-chain size-bindings (Collect size-atom))]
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
     (Let x (rco-exp rhs) (rco-exp body))]
    [(If cnd thn els)
     (If (rco-exp cnd) (rco-exp thn) (rco-exp els))]
    [(GetBang x) (GetBang x)]
    [(SetBang x rhs)
     (SetBang x (rco-exp rhs))]
    [(Begin es body)
     (Begin (map rco-exp es) (rco-exp body))]
    [(WhileLoop cnd body)
     (WhileLoop (rco-exp cnd) (rco-exp body))]

    [_ (error "rco-exp unhandled case ~a" e)]))

;; remove-complex-opera* : Lalloc -> Lalloc^mon
(define (remove-complex-opera* p)
  (match p
    [(Program info e) (Program info (rco-exp e))]
    [_ (error "remove-complex-opera* unhandled case ~a" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Explicate Control
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Effect position:
;; Evaluate e only for its side effects, then continue with cont.
(define (explicate-effect e cont)
  (match e
    ;; Pure expressions: no side effect, discard result.
    [(Var _) cont]
    [(Int _) cont]
    [(Bool _) cont]
    [(Void) cont]
    [(GetBang _) cont]
    [(GlobalValue _) cont]

    [(Collect n)
     (delay (Seq (Collect n) (force cont)))]
    [(Allocate size type)
     (delay (Seq (Allocate size type) (force cont)))]
    [(AllocateArray len-e type)
     (delay (Seq (AllocateArray len-e type) (force cont)))]

    ;; read is effectful even when its result is discarded.
    [(Prim 'read '())
     (delay (Seq (Prim 'read '()) (force cont)))]
    [(Prim 'vector-set! (list _atm1 _idx _atm2))
     (delay (Seq e (force cont)))]
    [(Prim 'vectorof-set! (list _atm1 _idx _atm2))
     (delay (Seq e (force cont)))]
    ;; All other primitives are pure.
    [(Prim _ _) cont]
    [(Let x rhs body)
     (explicate-assign rhs x (explicate-effect body cont))]
    [(If cnd thn els)
     (explicate-pred cnd
                     (explicate-effect thn cont)
                     (explicate-effect els cont))]
    [(SetBang x rhs)
     (explicate-assign rhs x cont)]
    [(Begin es body)
     (explicate-effects (append es (list body)) cont)]
    [(WhileLoop cnd body)
     (explicate-loop cnd body cont)]
    [_ (error 'explicate-effect "unhandled case: ~a" e)]))

(define (explicate-effects es cont)
  (foldr (lambda (e acc) (explicate-effect e acc))
         cont
         es))

;; while loop:
;;   loop:
;;     if cnd goto body, goto cont
;;   body:
;;     body effects
;;     goto loop
(define (explicate-loop cnd body cont)
  (define loop-label (gensym 'block))
  (define body^ (explicate-effect body (delay (Goto loop-label))))
  (define cnd^ (explicate-pred cnd body^ cont))
  (set! basic-blocks
        (cons (cons loop-label (force cnd^)) basic-blocks))
  (delay (Goto loop-label)))

(define (explicate-pred cnd thn els)
  (match cnd
    [(Var x)
     (delay
       (IfStmt (Prim 'eq? (list (Var x) (Bool #t)))
               (force (create-block thn)) (force (create-block els))))]
    [(Let x rhs body)
     (explicate-assign rhs x
                       (create-block
                         (explicate-pred body thn els)))]
    [(Prim 'not (list e))
     (explicate-pred e els thn)]
    [(Prim op es) #:when (memq op '(eq? <= < > >= vector-ref vectorof-ref))
     (delay
       (IfStmt (Prim op es) (force (create-block thn))
               (force (create-block els))))]
    [(Bool #t) thn]
    [(Bool #f) els]
    [(If cnd^ thn^ els^)
     (define thn-goto (create-block thn))
     (define els-goto (create-block els))
     (explicate-pred cnd^
                     (explicate-pred thn^ thn-goto els-goto)
                     (explicate-pred els^ thn-goto els-goto))]
    [(GetBang x)
     (delay
       (IfStmt (Prim 'eq? (list (Var x) (Bool #t)))
               (force (create-block thn)) (force (create-block els))))]
    [(Begin es body)
     (explicate-effects es (explicate-pred body thn els))]
    [_ (error "explicate-pred unhandled case ~a" cnd)]))

(define (explicate-assign e x cont)
  (match e
    [(Let y rhs body)
     (explicate-assign rhs y (explicate-assign body x cont))]
    [(If cnd thn els)
     (define join (create-block cont))
     (explicate-pred cnd
                     (explicate-assign thn x join)
                     (explicate-assign els x join))]
    [(GetBang y)
     (delay (Seq (Assign (Var x) (Var y))
                 (force cont)))]
    ;; (set! y rhs) returns void.
    [(SetBang y rhs)
     (explicate-assign rhs y
                       (explicate-assign (Void) x cont))]
    [(Begin es body)
     (explicate-effects es (explicate-assign body x cont))]
    [(WhileLoop cnt body)
     (explicate-loop cnt body (explicate-assign (Void) x cont))]
    [_ (delay (Seq (Assign (Var x) e) (force cont)))]))

(define (explicate-tail e)
  (match e
    [(Let x rhs body)
     (explicate-assign rhs x (explicate-tail body))]
    [(If cnd thn els)
     (explicate-pred cnd
                     (explicate-tail thn)
                     (explicate-tail els))]
    [(GetBang x)
     (delay (Return (Var x)))]
    [(SetBang x rhs)
     (explicate-assign rhs x (delay (Return (Void))))]
    [(Begin es body)
     (explicate-effects es (explicate-tail body))]
    [(WhileLoop cnd body)
     (explicate-loop cnd body (delay (Return (Void))))]
    [(Collect n)
     (delay (Seq (Collect n) (delay (Return (Void)))))]
    [(Prim 'vector-set! _)
     (delay (Seq e (delay (Return (Void)))))]
    [(Prim 'vectorof-set! _)
     (delay (Seq e (delay (Return (Void)))))]
    [_ (delay (Return e))]))

(define basic-blocks '())
(define (create-block tail)
  (delay
    (define t (force tail))
    (match t
      [(Goto label) (Goto label)]
      [_
       (let ([label (gensym 'block)])
         (set! basic-blocks (cons (cons label t) basic-blocks))
         (Goto label))])))

;; explicate-control : Lalloc^mon -> Ctup
(define (explicate-control p)
  (match p
    [(Program info e)
     (set! basic-blocks '())
     (define start (force (explicate-tail e)))
     (CProgram info (cons (cons 'start start) basic-blocks))]
    [_ (error "explicate-control unhandled case ~a" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Select Instructions
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(define (select-instr-atm atm)
  (match atm
    [(Int n)
     (Imm n)]
    [(Var x)
     (Var x)]
    [(Bool #t)
     (Imm 1)]
    [(Bool #f)
     (Imm 0)]
    [(Void)
     (Imm 0)]
    [_ (error "select-atm unhandled case" atm)]))

(define (cc cmp)
  (match cmp
    ['eq? 'e]
    ['< 'l]
    ['<= 'le]
    ['> 'g]
    ['>= 'ge]))

(define (pointer-type? ty)
  (match ty
    [`(Vector ,_ ...) #t]
    [`(Vectorof ,_) #t]
    [_ #f]))

(define (pointer-var? v dict)
  (pointer-type? (dict-ref dict (Var-name v) #f)))

;; tuple-tag : compute the constant part of a tuple's tag.
;; The input is the full tuple type (Vector t0 ... tn-1).
;; Tag layout: bit 0 is always 1; bits 1..6 hold the field count;
;; if field i has a pointer type (Vector/Vectorof), bit (7+i) is set
;; so the garbage collector knows which fields to trace.
(define (tuple-tag type)
  (match type
    [`(Vector ,field-types ...)
     (for/fold ([tag (bitwise-ior 1 (arithmetic-shift (length field-types) 1))])
               ([field-type (in-list field-types)]
                [i (in-naturals)])
       (if (pointer-type? field-type)
           (bitwise-ior tag (arithmetic-shift 1 (+ i 7)))
           tag))]
    [_ (error 'tuple-tag "expected Vector type, got ~a" type)]))

;; array-tag-const : compute the constant part of an array's tag.
;; Array tag layout: bit 0 is always 1; bit 1 indicates whether the
;; element type is a pointer type; bits 2..61 hold the array length
;; (filled in at runtime by len << 2); bit 62 is always 1 to mark an
;; array object; bit 63 is reserved and stays 0.
(define (array-tag-const ty)
  (match ty
    [`(Vectorof ,elt-type)
     (bitwise-ior 1
                  (if (pointer-type? elt-type) 2 0)
                  (arithmetic-shift 1 62))]
    [_
     (error 'array-tag-const "expected Vectorof type, got ~a" ty)]))

(define (select-array-address array idx)
  (list
    ;; r11 = array base
    (Instr 'movq (list (select-instr-atm array) (Reg 'r11)))
    ;; rax = index
    (Instr 'movq (list (select-instr-atm idx) (Reg 'rax)))
    ;; rax = index + 1
    (Instr 'addq (list (Imm 1) (Reg 'rax)))
    ;; rax = (index + 1) * 8
    (Instr 'salq (list (Imm 3) (Reg 'rax)))
    ;; r11 = array + (index + 1) * 8
    (Instr 'addq (list (Reg 'rax) (Reg 'r11)))))

(define (select-alloc-array len type lhs)
  (define len-atm (select-instr-atm len))
  (define tag-const (array-tag-const type))
  (append
    (list
      ;; r11 = len << 2
      (Instr 'movq (list len-atm (Reg 'r11)))
      (Instr 'salq (list (Imm 2) (Reg 'r11)))
      ;; rax = constant tag
      (Instr 'movq (list (Imm tag-const) (Reg 'rax)))
      ;; rax = (len << 2) + constant tag
      (Instr 'addq (list (Reg 'r11) (Reg 'rax)))
      ;; r11 = old free_ptr, i.e. the new array address
      (Instr 'movq (list (Global 'free_ptr) (Reg 'r11)))
      ;; write array tag
      (Instr 'movq (list (Reg 'rax) (Deref 'r11 0)))
      ;; rax = (len + 1) * 8
      (Instr 'movq (list len-atm (Reg 'rax)))
      (Instr 'addq (list (Imm 1) (Reg 'rax)))
      (Instr 'salq (list (Imm 3) (Reg 'rax)))
      ;; free_ptr += bytes
      (Instr 'addq (list (Reg 'rax) (Global 'free_ptr))))
    (if lhs
        (list (Instr 'movq (list (Reg 'r11) lhs)))
        '())))

(define (select-instr-assign lhs rhs)
  (match rhs
    [(or (Int _) (Var _) (Bool _) (Void))
     (list (Instr 'movq (list (select-instr-atm rhs) lhs)))]
    [(Prim 'read '())
     (list (Callq 'read_int 0)
           (Instr 'movq (list (Reg 'rax) lhs)))]
    [(Prim 'exit '())
     (list (Instr 'movq (list (Imm 255) (Reg 'rdi)))
           (Callq 'exit 1))]
    [(Prim '- (list atm))
     (list (Instr 'movq (list (select-instr-atm atm) lhs))
           (Instr 'negq (list lhs)))]
    [(Prim '+ (list atm1 atm2))
     (list (Instr 'movq (list (select-instr-atm atm1) lhs))
           (Instr 'addq (list (select-instr-atm atm2) lhs)))]
    [(Prim '- (list atm1 atm2))
     (list (Instr 'movq (list (select-instr-atm atm1) lhs))
           (Instr 'subq (list (select-instr-atm atm2) lhs)))]
    [(Prim '* (list atm1 atm2))
     ;; Compute into rax because the imulq destination must be a register.
     (list (Instr 'movq (list (select-instr-atm atm1) (Reg 'rax)))
           (Instr 'imulq (list (select-instr-atm atm2) (Reg 'rax)))
           (Instr 'movq (list (Reg 'rax) lhs)))]
    [(Prim '- (list atm1 atm2))
     (list (Instr 'movq (list (select-instr-atm atm1) lhs))
           (Instr 'subq (list (select-instr-atm atm2) lhs)))]
    [(Prim 'not (list atm))
     (list (Instr 'movq (list (select-instr-atm atm) lhs))
           (Instr 'xorq (list (Imm 1) lhs)))]
    [(Prim cmp (list atm1 atm2))
     #:when (memq cmp '(eq? <= < > >=))
     (list (Instr 'cmpq (list (select-instr-atm atm2) (select-instr-atm atm1)))
           (Instr 'set (list (cc cmp) (Reg 'al)))
           (Instr 'movzbq (list (Reg 'al) lhs)))]
    [(Prim 'vector-set! (list tup (Int nth) rhs))
     (list (Instr 'movq (list (select-instr-atm tup) (Reg 'r11)))
           (Instr 'movq (list (select-instr-atm rhs) (Deref 'r11 (* 8 (add1 nth)))))
           (Instr 'movq (list (Imm 0) lhs)))]
    [(Prim 'vector-ref (list tup (Int nth)))
     (list (Instr 'movq (list (select-instr-atm tup) (Reg 'r11)))
           (Instr 'movq (list (Deref 'r11 (* 8 (add1 nth))) lhs)))]
    [(Prim 'vector-length (list tup))
     (list (Instr 'movq (list (select-instr-atm tup) (Reg 'r11)))
           (Instr 'movq (list (Deref 'r11 0) (Reg 'r11)))
           (Instr 'sarq (list (Imm 1) (Reg 'r11)))
           (Instr 'andq (list (Imm 63) (Reg 'r11)))
           (Instr 'movq (list (Reg 'r11) lhs)))]
    [(Prim 'vectorof-length (list array))
     ;; Load the array and its tag, then clear bit 62 (array flag).
     (list (Instr 'movq (list (select-instr-atm array) (Reg 'r11)))
           (Instr 'movq (list (Deref 'r11 0) (Reg 'r11)))
           (Instr 'movq (list (Imm (arithmetic-shift 1 62)) (Reg 'rax)))
           (Instr 'xorq (list (Reg 'rax) (Reg 'r11)))
           ;; shift right by 2 to obtain the length
           (Instr 'sarq (list (Imm 2) (Reg 'r11)))
           (Instr 'movq (list (Reg 'r11) lhs)))]
    [(Prim 'vectorof-ref (list array idx))
     ;; Compute the element address in r11, then load the element.
     (append (select-array-address array idx)
             (list (Instr 'movq (list (Deref 'r11 0) lhs))))]
    [(Prim 'vectorof-set! (list array idx val))
     ;; Compute the element address in r11, store the value, and return 0
     ;; for the Void result.
     (append (select-array-address array idx)
             (list (Instr 'movq (list (select-instr-atm val) (Deref 'r11 0)))
                   (Instr 'movq (list (Imm 0) lhs))))]
    [(Collect size)
     (list (Instr 'movq (list (Reg 'r15) (Reg 'rdi)))
           (Instr 'movq (list (select-instr-atm size) (Reg 'rsi)))
           (Callq 'collect 2)
           (Instr 'movq (list (Imm 0) lhs)))]
    [(Allocate len type)
     (define bytes (* 8 (add1 len)))
     (define tag (tuple-tag type))
     (list (Instr 'movq (list (Global 'free_ptr) (Reg 'r11)))
           (Instr 'addq (list (Imm bytes) (Global 'free_ptr)))
           (Instr 'movq (list (Imm tag) (Deref 'r11 0)))
           (Instr 'movq (list (Reg 'r11) lhs)))]
    [(AllocateArray len type)
     ;; Delegate allocation to the shared helper.
     (select-alloc-array len type lhs)]
    [(GlobalValue x)
     (list (Instr 'movq (list (Global x) lhs)))]
    [_ (error "select-instr-assign" rhs)]))

(define (select-instr-stmt stmt)
  (match stmt
    [(Assign (Var lhs) (Prim '+ (list atm1 (Var x2)))) #:when (equal? lhs x2)
     (list (Instr 'addq (list (select-instr-atm atm1) (Var lhs))))]
    [(Assign (Var lhs) (Prim '+ (list (Var x1) atm2))) #:when (equal? lhs x1)
     (list (Instr 'addq (list (select-instr-atm atm2) (Var lhs))))]
    [(Assign (Var lhs) (Prim 'not (list (Var x)))) #:when (equal? lhs x)
     (list (Instr 'xorq (list (Imm 1) (Var lhs))))]
    [(Prim 'read '())
     (list (Callq 'read_int 0))]
    [(Prim 'exit '())
     (list (Instr 'movq (list (Imm 255) (Reg 'rdi)))
           (Callq 'exit 1))]
    [(Collect size)
     (list (Instr 'movq (list (Reg 'r15) (Reg 'rdi)))
           (Instr 'movq (list (select-instr-atm size) (Reg 'rsi)))
           (Callq 'collect 2))]
    [(Prim 'vector-set! (list tup (Int nth) rhs))
     (list (Instr 'movq (list (select-instr-atm tup) (Reg 'r11)))
           (Instr 'movq (list (select-instr-atm rhs) (Deref 'r11 (* 8 (add1 nth))))))]
    [(Prim 'vectorof-set! (list array idx val))
     (append (select-array-address array idx)
             (list (Instr 'movq (list (select-instr-atm val) (Deref 'r11 0)))))]
    [(Allocate len type)
     (define bytes (* 8 (add1 len)))
     (define tag (tuple-tag type))
     (list (Instr 'movq (list (Global 'free_ptr) (Reg 'r11)))
           (Instr 'addq (list (Imm bytes) (Global 'free_ptr)))
           (Instr 'movq (list (Imm tag) (Deref 'r11 0))))]
    [(AllocateArray len type)
     (select-alloc-array len type #f)]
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
    [(Goto label)
     (list (Jmp label))]
    [(IfStmt (Prim cmp (list atm1 atm2)) (Goto label1) (Goto label2))
     #:when (memq cmp '(eq? <= < > >=))
     (list (Instr 'cmpq (list (select-instr-atm atm2) (select-instr-atm atm1)))
           (JmpIf (cc cmp) label1)
           (Jmp label2))]
    [(IfStmt (Prim op (list tup nth)) (Goto label1) (Goto label2))
     #:when (memq op '(vector-ref vectorof-ref))
     (define e (Prim op (list tup nth)))
     (append (select-instr-assign (Reg 'rax) e)
             (list (Instr 'cmpq (list (Imm 1) (Reg 'rax)))
                   (JmpIf 'e label1)
                   (Jmp label2)
                   ))]
    [_ (error "select-instr-tail unhandled case" tail)]))

;; select-instructions : Carray -> x86Global
(define (select-instructions p)
  (match p
    [(CProgram info blocks)
     (define new-blocks
       (for/list ([(block-name e) (in-dict blocks)])
         (cons block-name (Block '() (select-instr-tail e)))))
     (X86Program info
                 new-blocks)]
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
     ;(define arg-passed-reg (list (Reg 'rdi) (Reg 'rsi) (Reg 'rdx) (Reg 'rcx) (Reg 'r8) (Reg 'r9)))
     ;(list->set (take arg-passed-reg n))]
     (define arg-passed-reg
       (for/list ([r (in-vector arg-registers)])
         (Reg r)))
     (list->set (take arg-passed-reg n))]
    [(Retq)
     (set (Reg 'rsp))]
    [(Instr op (list src dst))
     #:when (memq op '(eq? cmpq andq salq sarq xorq imulq))
     (set-union (location src) (location dst))]
    [(Instr 'set (list cc _)) #:when (memq cc '(eq? e ne l le g ge))
     (set)]
    [(Instr 'movzbq (list src dst))
     (set-union (location src) (offset-base-location dst))]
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
     ;(set (Reg 'rax) (Reg 'rcx) (Reg 'rdx) (Reg 'rsi) (Reg 'rdi) (Reg 'r8) (Reg 'r9) (Reg 'r10) (Reg 'r11))
     (for/set ([r (in-set caller-save)])
       (Reg r))]
    [(Retq)
     (set (Reg 'rsp))]
    [(Instr op (list _ dst))
     #:when (memq op '(eq? andq salq sarq xorq imulq))
     (written-location dst)]
    [(Instr 'cmpq (list _ _))
     (set)]
    [(Instr 'set (list cc dst)) #:when (memq cc '(eq? e ne l le g ge))
     (written-location dst)]
    [(Instr 'movzbq (list _ dst))
     (written-location dst)]
    [_ (set)]))

(define (analyze-dataflow G transfer bottom join)
  (define trans-G (transpose G))
  (define vertices (get-vertices G))
  (define initial-mapping
    (for/hash ([v (in-list vertices)])
      (values v bottom)))

  (let loop ([worklist vertices]
             [mapping initial-mapping])
    (match worklist
      ['()
       mapping]
      [(cons node rest)
       (define input
         (for/fold ([state bottom])
                   ([pred (in-neighbors trans-G node)])
           (join state (hash-ref mapping pred bottom))))
       (define output (transfer node input))
       (if (equal? output (hash-ref mapping node bottom))
           (loop rest mapping)
           (loop (append (in-neighbors G node) rest)
                 (hash-set mapping node output)))])))

;; uncover-live : x86Global -> x86Global
(define (uncover-live p)
  (match p
    [(X86Program info blocks)
     (define conclusion-set (set (Reg 'rax) (Reg 'rsp)))

     (define (build-cfg blocks)
       (define cfg (make-multigraph '()))
       (add-vertex! cfg 'conclusion)
       (for ([(label _) (in-dict blocks)])
         (add-vertex! cfg label))
       (for ([(label block) (in-dict blocks)])
         (match block
           [(Block _ instrs)
            (for ([instr (in-list instrs)])
              (match instr
                [(or (Jmp tolabel) (JmpIf _ tolabel))
                 (add-directed-edge! cfg label tolabel)]
                [(Retq)
                 (add-directed-edge! cfg label 'conclusion)]
                [_ (void)]))]))
       cfg)

     (define (analyze-instrs instrs live-after)
       (for/fold ([live live-after]
                  [after-sets '()])
                 ([instr (in-list (reverse instrs))])
         (let ([live-before
                (set-union (set-subtract live (W instr))
                           (R instr))])
           (values live-before
                   (cons live after-sets)))))

     (define (transfer label live-after)
       (if (eq? label 'conclusion)
           conclusion-set
           (match (dict-ref blocks label)
             [(Block _ instrs)
              (define-values (live-in _after-sets)
                (analyze-instrs instrs live-after))
              live-in])))

     (define cfg (build-cfg blocks))
     ;; find the fixed points
     (define label->live-before
       (analyze-dataflow (transpose cfg) transfer (set) set-union))

     (define (get-live-after label)
       (for/fold ([state (set)])
                 ([succ (in-neighbors cfg label)])
         (set-union state (hash-ref label->live-before succ (set)))))

     (define (new-block block live-after)
       (match-define (Block block-info instrs) block)
       (define-values (_live-in after-sets)
         (analyze-instrs instrs live-after))
       (Block (dict-set block-info 'live-after after-sets)
              instrs))

     (define (liveness-analyze)
       (for/list ([(label block) (in-dict blocks)])
         (cons label (new-block block (get-live-after label)))))

     (X86Program info (liveness-analyze))]
    [_ (error 'uncover-live "unhandled ~a" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Build Interference
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; build-interference : x86Global -> x86Global
(define (build-interference p)
  (match p
    [(X86Program info blocks)
     (define graph (undirected-graph '()))

     (define (add-vertex-if-absent! vertex)
       (unless (has-vertex? graph vertex)
         (add-vertex! graph vertex)))

     (define callee-save-locs
       (for/set ([r (in-set (callee-save-for-alloc))])
         (Reg r)))

     (define (init-vertices instrs live-after)
       (for* ([lafter (in-list live-after)]
              [v (in-set lafter)])
         (add-vertex-if-absent! v))

       (for ([instr (in-list instrs)])
         (for ([v (in-set (set-union (R instr) (W instr)))])
           (add-vertex-if-absent! v))))

     (define (build-interference-graph instrs live-after)
       (define locals-types (dict-ref info 'locals-types))
       (for ([instr (in-list instrs)]
             [lafter (in-list live-after)])
         (match instr
           ;; 1. If instruction Ik is a move/movzbq instruction of the form movq s, d,
           ;; then for every v ∈ Lafter (k) ,if v ̸= d and v ̸= s ,add the edge (d ,v).
           [(Instr mv (list src dst))
            #:when (memq mv '(movq movzbq))
            #:when (or (Var? dst) (Reg? dst))
            (for ([v (in-set lafter)])
              (when (and (not (equal? v src))
                         (not (equal? v dst)))
                (add-edge! graph dst v)))]

           ;; 2. For any other instruction Ik, for every d ∈ W(k) and every v ∈ Lafter(k),
           ;; if v ̸= d, add the edge (d ,v)
           [_
            (for* ([d (in-set (W instr))]
                   [v (in-set lafter)])
              (when (not (equal? d v))
                (add-edge! graph d v)))

            ;; (Callq 'collect _)
            (define Callq-Collect? (and (Callq? instr)
                                        (eq? (Callq-target instr) 'collect)))
            ;; adding interference edges between the call-live tuple-typed variables and
            ;; all the callee-saved registers
            (when Callq-Collect?
              (for* ([v (in-set lafter)]
                     #:when (and (Var? v)
                                 (pointer-var? v locals-types))
                     [r (in-set callee-save-locs)])
                (add-edge! graph v r)))])))

     (for ([block (in-dict-values blocks)])
       (match-define (Block block-info instrs) block)
       (init-vertices instrs (dict-ref block-info 'live-after)))

     (for ([r (in-set callee-save-locs)])
       (add-vertex-if-absent! r))

     (for ([block (in-dict-values blocks)])
       (match-define (Block block-info instrs) block)
       (build-interference-graph instrs (dict-ref block-info 'live-after)))

     ;;(print-graph interference-graph)
     (define new-info (dict-set info 'conflicts graph))
     (X86Program new-info blocks)]
    [_ (error "build-interference unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Allocate Registers
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Allocation with move biasing (book section 3.7).
;;
;; Pseudocode:
;;   1. build the move graph: a vertex for every variable and allocatable
;;      register, and an edge for every movq that relates two of them.
;;   2. bucket every vertex by saturation, starting in bucket 0; pre-color
;;      the reserved registers, which raises the saturation of their
;;      uncolored neighbors.
;;   3. repeat until every vertex is colored:
;;        take the vertices of the highest non-empty saturation bucket;
;;        choose the candidate that can take a free color matching a
;;        move-related variable (break ties by move degree, then by order);
;;        choose its color: the smallest free register color that matches a
;;        move-related variable, otherwise the smallest free register color;
;;        only when no register color is free, do the same for stack slots;
;;        record the color and raise the saturation of the uncolored
;;        neighbors.
;;   4. translate the numeric colors to locations.
(define (build-move-graph instrs)
  (define graph (undirected-graph '()))
  (define (move-vertex? x)
    (match x
      [(Var _) #t]
      ;; A reserved register (negative color) can never receive an
      ;; allocatable color, so there is no point in tracking it.
      [(Reg r) (>= (register->color r) 0)]
      [_ #f]))
  (for ([instr (in-list instrs)])
    (match instr
      [(Instr 'movq (list src dst))
       (when (and (move-vertex? src)
                  (move-vertex? dst)
                  (not (equal? src dst)))
         (add-vertex! graph src)
         (add-vertex! graph dst)
         (add-edge! graph src dst))]
      [_ (void)]))
  graph)

(define (graph-color conflicts move-graph)
  ;; assigned : vertex -> integer color chosen so far (negative for
  ;; reserved registers); used to look up move-related colors while the
  ;; pass is still running.
  (define assigned (make-hash))
  (define vertices (get-vertices conflicts))
  (define move-vertices (get-vertices move-graph))
  (define k (num-registers-for-alloc))
  (define n (length vertices))
  ;; vertex-index : deterministic tie-break between equally good vertices.
  (define vertex-index
    (for/hash ([v (in-list vertices)]
               [i (in-naturals)])
      (values v i)))
  ;; adjacents : vertex -> set of colors used by its colored neighbors.
  (define adjacents (make-hash))
  ;; sat : vertex -> saturation, the size of its adjacents set.
  (define sat (make-hash))
  ;; ---------------------------------------------------------------------
  ;; Saturation-bucket priority structure.
  ;;
  ;; The saturation of an uncolored vertex is the number of *distinct*
  ;; colors already used by its colored neighbors.  Colors, not neighbors:
  ;; several neighbors can share one color (e.g. a common stack slot), and
  ;; such a color must be counted once.  A vertex of degree d has saturation
  ;; in [0, d], and since d <= n-1 all saturations fit in the vector below.
  ;;
  ;;   buckets[s] = list of still-uncolored vertices with saturation s
  ;;   max-sat    = largest s whose bucket is non-empty
  ;;
  ;; The order inside a bucket is irrelevant: choose-best looks at the whole
  ;; top bucket and picks the most move-preferred candidate.
  ;;
  ;; Operations:
  ;;   bucket-add!  v s   : cons v onto buckets[s], set sat[v] = s, raise
  ;;                        max-sat when s exceeds it.  O(1).
  ;;   bucket-remove! v s : filter v out of buckets[s]; if that emptied the
  ;;                        top bucket, walk max-sat down to the next
  ;;                        non-empty one.  O(size of the bucket), and the
  ;;                        downward walk is amortized linear because max-sat
  ;;                        rises by at most one per bucket-add!.
  ;;   bump-saturation! v : bucket-remove! v from sat[v] and bucket-add! it
  ;;                        at sat[v]+1.  Called only when v gains a new
  ;;                        color (repeated colors do not move it).
  ;;
  ;; Life cycle of a vertex: initialized in bucket 0; bumped once per new
  ;; color appearing among its colored neighbors; deleted from the buckets
  ;; by color-vertex! when it gets colored.  Pre-colored reserved registers
  ;; are only transient bucket-0 members: they are removed immediately after
  ;; initialization by color-vertex!, which also raises the saturation of
  ;; their neighbors.
  ;; ---------------------------------------------------------------------
  (define buckets (make-vector (add1 n) '()))
  (define max-sat 0)

  (define (adjacents-of v)
    (hash-ref adjacents v (set)))

  (define (bucket-add! v s)
    (vector-set! buckets s (cons v (vector-ref buckets s)))
    (hash-set! sat v s)
    (when (> s max-sat)
      (set! max-sat s)))

  (define (bucket-remove! v s)
    (define bucket (vector-ref buckets s))
    (vector-set! buckets s
                 (filter (lambda (u) (not (equal? u v))) bucket))
    (when (and (= s max-sat) (null? (vector-ref buckets s)))
      (let loop ()
        (when (and (> max-sat 0)
                   (null? (vector-ref buckets max-sat)))
          (set! max-sat (sub1 max-sat))
          (loop)))))

  ;; A colored neighbor contributes a color to v's adjacents set, so v
  ;; moves up exactly one bucket.  Callers must check first that the color
  ;; is really new for v; otherwise the count would drift above the true
  ;; saturation and the bucket order would no longer be "most constrained
  ;; first".
  (define (bump-saturation! v)
    (define old (hash-ref sat v 0))
    (bucket-remove! v old)
    (bucket-add! v (add1 old)))

  ;; Color v: raise the saturation of its still-uncolored neighbors (each
  ;; one may move up one bucket), then delete v itself from the bucket
  ;; structure and remember its color.  Coloring a vertex never adds it
  ;; back to the buckets, so buckets only ever shrink towards the end of
  ;; the run.
  (define (color-vertex! v color)
    (define old-sat (hash-ref sat v 0))
    (for ([u (in-list (get-neighbors conflicts v))])
      (unless (or (equal? u v) (hash-has-key? assigned u))
        ;; Only a *new* color entry expands u's adjacency set; two colored
        ;; neighbors can share one color (e.g. a common stack slot), and
        ;; saturation counts distinct colors, not colored neighbors.
        (define a (adjacents-of u))
        (unless (set-member? a color)
          (hash-set! adjacents u (set-add a color))
          (bump-saturation! u))))
    (bucket-remove! v old-sat)
    (hash-remove! sat v)
    (hash-set! assigned v color))

  ;; smallest free color in [lo, hi), or #f when the range is exhausted.
  (define (smallest-free adjacents lo hi)
    (let loop ([c lo])
      (cond [(>= c hi) #f]
            [(set-member? adjacents c) (loop (+ c 1))]
            [else c])))

  ;; Move-graph neighbors of v; vertices that take part in no movq are not
  ;; members of the move graph, so they simply have no move-related colors.
  (define (move-neighbors v)
    (if (member v move-vertices)
        (get-neighbors move-graph v)
        '()))

  ;; Colors of the move-related variables that are already colored.
  (define (move-colors v)
    (for/set ([u (in-list (move-neighbors v))]
              #:when (hash-has-key? assigned u))
      (hash-ref assigned u)))

  ;; Choose the color of v.  Prefer the color of a move-related variable
  ;; when it is still free for v.  Registers always win over stack slots:
  ;; stack colors are considered only when every register color is taken.
  (define (calc-color v)
    (define adj (adjacents-of v))
    (define moves (move-colors v))
    (define (free-move-color lo hi)
      (for/first ([c (in-set moves)]
                  #:when (and (>= c lo)
                              (< c hi)
                              (not (set-member? adj c))))
        c))
    (cond
      [(smallest-free adj 0 k)
       (or (free-move-color 0 k)
           (smallest-free adj 0 k))]
      [else
       (or (free-move-color k (+ k n))
           (smallest-free adj k (+ k n)))]))

  ;; Can v take a move-related color right now?
  (define (preferred? v)
    (define color (calc-color v))
    (and color (set-member? (move-colors v) color)))

  ;; Number of already-colored move-related variables whose color is free
  ;; for v; a stronger preference wins when several candidates qualify.
  (define (move-degree v)
    (for/sum ([u (in-list (move-neighbors v))]
              #:when (hash-has-key? assigned u))
      (define color (hash-ref assigned u))
      (if (set-member? (adjacents-of v) color) 0 1)))

  ;; choose-best : (listof vertex) -> vertex
  ;;
  ;; Pick the next vertex to color among `candidates`, all of which share
  ;; the highest saturation: the bucket structure already enforces "most
  ;; saturated first", so this function only breaks the remaining ties.
  ;;
  ;; Every candidate is scored by the lexicographic triple
  ;;
  ;;   (preferred? v, move-degree v, -vertex-index v)
  ;;
  ;; where
  ;;   1. preferred?     -- v can immediately take a color that an already
  ;;      colored move-related variable uses.  Such a move becomes a
  ;;      trivial (eventually deleted) movq, so these candidates go first.
  ;;      calc-color enforces register-over-stack when computing the color,
  ;;      so a move color is only "preferred" when taking it is legal.
  ;;   2. move-degree    -- among equally preferred candidates, the one with
  ;;      the largest number of still-free move-related colors has the best
  ;;      chance to coalesce later, so it wins.
  ;;   3. -vertex-index  -- deterministic tie-break (the book breaks such
  ;;      ties randomly); earlier vertices in get-vertices order win.
  ;;
  ;; The fold is a plain argmax: it starts from the first candidate and
  ;; replaces it only when the key is *strictly* larger, so equal keys keep
  ;; the earlier candidate.  Cost per call is
  ;; O(|candidates| * (degree + |move colors|)).
  (define (choose-best candidates)
    ;; Score vector of v; compared lexicographically by key>? below.
    (define (key v)
      (vector (if (preferred? v) 1 0)
              (move-degree v)
              (- (hash-ref vertex-index v))))
    ;; Strict lexicographic > on score vectors: for/or walks the components
    ;; and the first differing one decides; #f means "equal so far, keep
    ;; looking".  A missing component would end the walk, but all keys have
    ;; exactly three entries.
    (define (key>? a b)
      (for/or ([x (in-vector a)]
               [y (in-vector b)])
        (cond [(> x y) #t]
              [(< x y) #f]
              [else #f])))
    ;; argmax over the candidate list, first candidate on ties.
    (for/fold ([best (car candidates)]) ([v (in-list (cdr candidates))])
      (if (key>? (key v) (key best))
          v
          best)))

  ;; Initialize the buckets and pre-color the reserved registers; this
  ;; raises the saturation of their uncolored neighbors.
  (for ([v (in-list vertices)])
    (bucket-add! v 0))
  (for ([v (in-list vertices)] #:when (Reg? v))
    (match-define (Reg r) v)
    (color-vertex! v (register->color r)))

  ;; Color vertices in order of decreasing saturation.  Each round takes
  ;; the whole top bucket (the vertices sharing the highest saturation),
  ;; lets choose-best pick one of them, and colors it; the others stay in
  ;; the bucket and are reconsidered after their saturation is refreshed by
  ;; the newly colored vertex.  The loop ends when every vertex, reserved
  ;; registers included, has an entry in assigned.
  (let loop ()
    (when (< (hash-count assigned) n)
      (define candidates (vector-ref buckets max-sat))
      (define chosen (choose-best candidates))
      (color-vertex! chosen (calc-color chosen))
      (loop)))
  (for/hash ([(v c) (in-hash assigned)]
             #:when (Var? v))
    (values v c)))

;; assign-locations : (hashof Var integer) (dictof symbol type)
;;   -> (values (hashof Var location) (listof Reg) count-of-normal-slots count-of-root-slots)
;;
;; Convert the abstract colors from graph-color into concrete x86 operands.
;; Stack slots are allocated per stack color (so variables that share a
;; stack color share a slot), separately for the ordinary stack and the
;; root stack.
(define (assign-locations colors locals-types)
  (define k (num-registers-for-alloc))

  (define used-callee
    (for/set ([(_v c) (in-hash colors)]
              #:when (and (< c k)
                          (set-member? callee-save (color->register c))))
      (Reg (color->register c))))

  (define normal-colors
    (for/set ([(v c) (in-hash colors)]
              #:when (and (>= c k)
                          (not (pointer-var? v locals-types))))
      c))
  (define root-colors
    (for/set ([(v c) (in-hash colors)]
              #:when (and (>= c k)
                          (pointer-var? v locals-types)))
      c))

  ;; Saved callee-saved registers occupy -8 .. -8C(%rbp), so ordinary
  ;; stack spill slots must be placed below them (shifted down by 8C).
  ;; The root stack uses its own %r15 base and is not shifted.
  (define 8C (* 8 (set-count used-callee)))
  (define normal-color->loc
    (for/hash ([(c i) (in-indexed (sort (set->list normal-colors) <))])
      (values c (Deref 'rbp (- (* -8 (add1 i)) 8C)))))
  (define root-color->loc
    (for/hash ([(c i) (in-indexed (sort (set->list root-colors) <))])
      (values c (Deref rootstack-reg (* -8 (add1 i))))))

  (define var->locs
    (for/hash ([(v c) (in-hash colors)])
      (cond
        [(< c k)
         (values v (Reg (color->register c)))]
        [(pointer-var? v locals-types)
         (values v (hash-ref root-color->loc c))]
        [else
         (values v (hash-ref normal-color->loc c))])))

  (values var->locs
          (set->list used-callee)
          (set-count normal-colors)
          (set-count root-colors)))

;; allocate-registers : x86Global -> x86Global
(define (allocate-registers p)
  (match p
    [(X86Program info blocks)
     (define locals-types (dict-ref info 'locals-types))
     (define conflicts (dict-ref info 'conflicts))
     (define all-instrs
       (for*/list ([block (in-dict-values blocks)]
                   [instr (in-list (Block-instr* block))])
         instr))
     (define move-graph (build-move-graph all-instrs))
     (define colors (graph-color conflicts move-graph))

     (unless (= (dict-count locals-types)
                (dict-count colors))
       (error "locals-types and colors have different counts"))

     (define-values (var->locs used-callee normal-slot-count root-slot-count)
       (assign-locations colors locals-types))

     (define info^
       (dict-set info 'used-callee used-callee))
     ;; A = align (8S + 8C) - 8C
     (define 8S (* 8 normal-slot-count))
     (define 8C (* 8 (length used-callee)))
     (define stack-space (- (align (+ 8S 8C) 16) 8C))
     (define info^^ (dict-set info^ 'stack-space stack-space))
     (define new-info
       (dict-set info^^ 'num-root-spills root-slot-count))

     (define (replace-var arg)
       (match arg
         [(Var x) (dict-ref var->locs (Var x))]
         [_ arg]))
     (define (new-instrs instrs)
       (for/list ([instr instrs])
         (match instr
           [(Instr name args)
            (Instr name (map replace-var args))]
           [_ instr])))

     (define new-blocks
       (for/list ([(label block) (in-dict blocks)])
         (match-define (Block block-info instrs) block)
         (cons label
               (Block block-info
                      (new-instrs instrs)))))

     (X86Program new-info new-blocks)]
    [_ (error "allocate-registers unhandled case" p)])
  )

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Remove Jumps
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; remove-jumps : x86Global -> x86Global
(define (remove-jumps p)
  (match p
    [(X86Program info blocks)
     (define (build-incoming blocks)
       (for*/fold ([ht (hash)])
                  ([(label block) (in-dict blocks)]
                   [instr (in-list (Block-instr* block))])
         (match instr
           [(or (Jmp target)
                (JmpIf _ target))
            (hash-update ht target
                         (lambda (old) (cons (cons label instr) old))
                         '())]
           [_ ht])))

     (define (try-merge blocks)
       (define incoming (build-incoming blocks))
       (define labels (map car blocks))
       (for/first ([(target edges) (in-dict incoming)]
                   #:unless (or (eq? target 'start)
                                (not (member target labels))))
         (match edges
           [(list (cons pred (Jmp t)))
            #:when (and (not (eq? pred target))
                        (equal? t target)
                        (let ([instrs (Block-instr* (dict-ref blocks pred))])
                          (and (pair? instrs)
                               (equal? (last instrs) (Jmp target)))))
            (cons target pred)]
           [_ #f])))

     (define (merge-once blocks)
       (define merge-labels (try-merge blocks))
       (if merge-labels
           (let* ([target (car merge-labels)]
                  [pred (cdr merge-labels)]
                  [target-block (dict-ref blocks target)]
                  [pred-block (dict-ref blocks pred)]
                  [target-instrs (Block-instr* target-block)]
                  [pred-instrs (Block-instr* pred-block)]
                  ;[pred-info (Block-info pred-block)]
                  [merged-instrs (append (drop-right pred-instrs 1)
                                         target-instrs)]
                  [merged-block (Block '() merged-instrs)])
             (for/list ([(label block) (in-dict blocks)]
                        #:unless (equal? label target))
               (if (equal? label pred)
                   (cons label merged-block)
                   (cons label block))))
           #f))

     (let loop ([blocks blocks])
       (define new-blocks (merge-once blocks))
       (if new-blocks
           (loop new-blocks)
           (X86Program info blocks)))]
    [_ (error "remove-jumps unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Patch Instructions
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; patch-instructions : x86Global -> x86Global
(define (patch-instructions p)
  (match p
    [(X86Program info blocks)
     (define INT32-MAX (- (expt 2 31) 1))
     (define INT32-MIN (expt -2 31))
     (define (patch-all instrs)
       (append-map
         (lambda (instr)
           (match instr
             [(Instr 'movq (list src dst)) #:when (equal? src dst)
              '()]
             ;; op: movq, addq, subq
             [(Instr op (list (Deref r1 offset1) (Deref r2 offset2)))
              #:when (memq op '(movq addq subq cmpq))
              (list (Instr 'movq (list (Deref r1 offset1) (Reg 'rax)))
                    (Instr op (list (Reg 'rax) (Deref r2 offset2))))]
             [(Instr op (list (Imm n) (Deref r offset)))
              #:when (and (memq op '(movq addq subq cmpq))
                          (or (< n INT32-MIN) (> n INT32-MAX)))
              (list (Instr 'movq (list (Imm n) (Reg 'rax)))
                    (Instr op (list (Reg 'rax) (Deref r offset))))]
             ;; Do not use rax as scratch: r may be %rax itself (e.g. (+ (read) big-imm)),
             ;; which would become movq $n,%rax; addq %rax,%rax. r11 is not one of the
             ;; allocatable registers, and the movq/addq pair is adjacent (no call),
             ;; so r11 is safe.
             [(Instr op (list (Imm n) (Reg r)))
              #:when (and (memq op '(addq subq cmpq))
                          (or (< n INT32-MIN) (> n INT32-MAX)))
              (list (Instr 'movq (list (Imm n) (Reg 'r11)))
                    (Instr op (list (Reg 'r11) (Reg r))))]
             [(Instr 'cmpq (list arg1 (Imm n)))
              (list (Instr 'movq (list (Imm n) (Reg 'rax)))
                    (Instr 'cmpq (list arg1 (Reg 'rax))))]
             [(Instr 'movzbq (list src dst)) #:when (not (Reg? dst))
              (list (Instr 'movzbq (list src (Reg 'rax)))
                    (Instr 'movq (list (Reg 'rax) dst)))]
             [_ (list instr)]))
         instrs))

     (define new-blocks
       (for/list ([(label block) (in-dict blocks)])
         (match-define (Block block-info instrs) block)
         (cons label
               (Block block-info
                      (patch-all instrs)))))

     (X86Program info new-blocks)]
    [_ (error "patch-instructions unhandled case" p)]))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Prelude and Conclusion
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; prelude-and-conclusion : x86Global -> x86Global
(define (prelude-and-conclusion p)
  (match p
    [(X86Program info blocks)
     (define stack-space (dict-ref info 'stack-space))
     (define used-callee (dict-ref info 'used-callee))
     (define num-root-spills (dict-ref info 'num-root-spills))

     (define init-root-space (runtime-config:rootstack-size))
     (define init-heap-size (runtime-config:heap-size))
     (define used-root-space (* 8 num-root-spills))

     ;; Zero all newly allocated root-stack slots before any collect call
     ;; can observe them.
     (define zero-root-slots
       (for/list ([i (in-range num-root-spills)])
         (Instr 'movq (list (Imm 0) (Deref 'r15 (* 8 i))))))

     (define save-callee
       (map (lambda (reg) (Instr 'pushq (list reg)))
            used-callee))
     (define restore-callee
       (map (lambda (reg) (Instr 'popq (list reg)))
            (reverse used-callee)))

     (define init-root-stack
       (append (list (Instr 'movq (list (Imm init-root-space) (Reg 'rdi)))
                     (Instr 'movq (list (Imm init-heap-size) (Reg 'rsi)))
                     (Callq 'initialize 2)
                     ;; Set up the root stack for main.
                     (Instr 'movq (list (Global 'rootstack_begin)
                                        (Reg 'r15))))
               zero-root-slots
               (list (Instr 'addq (list (Imm used-root-space) (Reg 'r15))))))

     (define prelude
       (Block '()
              (append (list (Instr 'pushq (list (Reg 'rbp)))
                            (Instr 'movq (list (Reg 'rsp) (Reg 'rbp))))
                      save-callee
                      (list (Instr 'subq (list (Imm stack-space) (Reg 'rsp))))
                      init-root-stack
                      (list (Jmp 'start)))))
     (define conclusion
       (Block '()
              (append (list (Instr 'addq (list (Imm stack-space) (Reg 'rsp)))
                            (Instr 'subq (list (Imm used-root-space) (Reg 'r15))))
                      restore-callee
                      (list (Instr 'popq (list (Reg 'rbp)))
                            (Retq)
                            ))))
     (X86Program info
                 (append blocks
                         (list (cons 'main prelude)
                               (cons 'conclusion conclusion))))]
    [_ (error "prelude-and-conclusion unhandled case" p)]))

;; Define the compiler passes to be used by interp-tests and the grader
;; Note that your compiler file (the file that defines the passes)
;; must be named "compiler.rkt"
(define compiler-passes
  `(
    ;; Uncomment the following passes as you finish them.
    ("desugar struct" ,desugar-struct ,interp-Lvecof ,type-check-Lvecof)
    ("shrink" ,shrink ,interp-Lvecof ,type-check-Lvecof)
    ("uniquify" ,uniquify ,interp-Lvecof ,type-check-Lvecof-has-type)
    ("resolve" ,resolve ,interp-Lvecof ,type-check-Lvecof-has-type)
    ("check bounds" ,check-bounds ,interp-Lvecof ,type-check-Lvecof-has-type)
    ("expose allocation" ,expose-allocation ,interp-Lvecof-prime ,type-check-Lvecof)
    ("uncover get!" ,uncover-get! ,interp-Lvecof-prime ,type-check-Lvecof)
    ("remove complex opera*" ,remove-complex-opera* ,interp-Lvecof-prime ,type-check-Lvecof)
    ("explicate control" ,explicate-control ,interp-Cvecof ,type-check-Cvecof)
    ("instruction selection" ,select-instructions ,interp-pseudo-x86-2)
    ("uncover live" ,uncover-live ,interp-pseudo-x86-2)
    ("build interference" ,build-interference ,interp-pseudo-x86-2)
    ("allocate registers" ,allocate-registers ,interp-x86-2)
    ("remove jumps" ,remove-jumps ,interp-x86-2)
    ("patch instructions" ,patch-instructions ,interp-x86-2)
    ("prelude-and-conclusion" ,prelude-and-conclusion ,interp-x86-2)
    ))
