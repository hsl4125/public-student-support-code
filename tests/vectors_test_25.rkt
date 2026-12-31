(let ([a (make-vector 2 3)])
  (let ([t (vector (vector-ref a 0)
                   (begin
                     (vector-set! a 1 9)
                     (vector-ref a 1)))])
    (+ (vector-ref t 0) (vector-ref t 1))))
