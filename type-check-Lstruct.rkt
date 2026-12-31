#lang racket

(require "utilities.rkt")
(require "type-check-Lvecof.rkt")

(provide type-check-Lstruct
         type-check-Lstruct-class
         type-check-struct-mixin)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;;  Struct                                                     ;;
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Parse one StructDef into a list of (field-name field-type field-index)
(define (parse-struct-fields fields)
  (for/list ([f fields] [i (in-naturals)])
    (match f
      [`(,fname : ,ftype)
       (unless (type? ftype)
         (error 'type-check "invalid field type ~a" ftype))
       (list fname ftype i)]
      [_ (error 'type-check "ill-formed struct field ~a" f)])))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; type-check-struct-mixin

(define (type-check-struct-mixin super-class)
  (class super-class
    (super-new)
    (inherit check-type-equal?)

    ;; struct name -> list of (field-name field-type index)
    (define struct-ctors (make-hash))
    ;; accessor name -> (struct-name field-type index)
    (define struct-accessors (make-hash))
    ;; setter name -> (struct-name field-type index)
    (define struct-setters (make-hash))

    (define (clear-structs!)
      (hash-clear! struct-ctors)
      (hash-clear! struct-accessors)
      (hash-clear! struct-setters))

    (define (install-structs! defs)
      (clear-structs!)

      (for ([d (in-list defs)])
        (match d
          [(StructDef name fields)
           (define parsed (parse-struct-fields fields))
           (when (hash-has-key? struct-ctors name)
             (error 'type-check "duplicate struct definition ~a" name))
           (hash-set! struct-ctors name parsed)

           (for ([entry (in-list parsed)])
             (match-define (list fname ftype idx) entry)
             (define acc-name
               (string->symbol (format "~a-~a" name fname)))
             (define set-name
               (string->symbol (format "set-~a-~a!" name fname)))

             (when (hash-has-key? struct-accessors acc-name)
               (error 'type-check "duplicate accessor ~a" acc-name))
             (when (hash-has-key? struct-setters set-name)
               (error 'type-check "duplicate setter ~a" set-name))

             (hash-set! struct-accessors acc-name
                        (list name ftype idx))
             (hash-set! struct-setters set-name
                        (list name ftype idx)))]
          [_
           (error 'type-check "unexpected definition ~a" d)])))

    (define/override (type-check-exp env)
      (lambda (e)
        (match e
          [(Apply (Var f) args)
           (define-values (args^ arg-types)
             (for/lists (_as _ts)
                        ([a (in-list args)])
               ((type-check-exp env) a)))

           (cond
             [(hash-has-key? struct-ctors f)
              (define fields (hash-ref struct-ctors f))
              (unless (= (length args^) (length fields))
                (error 'type-check
                       "wrong number of arguments to struct constructor ~a" f))
              (for ([field (in-list fields)]
                    [arg-ty (in-list arg-types)])
                (match-define (list _ ftype _) field)
                (check-type-equal? ftype arg-ty e))
              (values (Apply (Var f) args^) f)]

             [(hash-has-key? struct-accessors f)
              (match-define (list sname ftype _idx)
                (hash-ref struct-accessors f))
              (unless (= (length args^) 1)
                (error 'type-check
                       "wrong number of arguments to accessor ~a" f))
              (check-type-equal? sname (car arg-types) e)
              (values (Apply (Var f) args^) ftype)]

             [(hash-has-key? struct-setters f)
              (match-define (list sname ftype _idx)
                (hash-ref struct-setters f))
              (unless (= (length args^) 2)
                (error 'type-check
                       "wrong number of arguments to setter ~a" f))
              (check-type-equal? sname (car arg-types) e)
              (check-type-equal? ftype (cadr arg-types) e)
              (values (Apply (Var f) args^) 'Void)]

             [else
              (error 'type-check "unknown struct operation ~a" f)])]

          [_ ((super type-check-exp env) e)])))

    (define/override (type-check-program p)
      (match p
        [(ProgramDefsExp info defs body)
         (install-structs! defs)
         (define-values (body^ ty) ((type-check-exp '()) body))
         (check-type-equal? ty 'Integer body)
         (ProgramDefsExp info defs body^)]

        [(Program info body)
         (clear-structs!)
         (define-values (body^ ty) ((type-check-exp '()) body))
         (check-type-equal? ty 'Integer body)
         (Program info body^)]

        [_
         (error 'type-check "unrecognized LStruct program ~a" p)]))
    ))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; type-check-Lstruct

(define type-check-Lstruct-class
  (type-check-struct-mixin type-check-Lvecof-class))

(define (type-check-Lstruct p)
  (send (new type-check-Lstruct-class) type-check-program p))
