(let ([a (make-vector 2 1)])
  (let ([b (make-vector 2 (begin
                            (vector-set! a 1 7)
                            (vector-ref a 1)))])
    (+ (vector-ref b 0) (vector-ref b 1))))
