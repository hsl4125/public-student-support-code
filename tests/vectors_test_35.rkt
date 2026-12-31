(let ([v (make-vector 3 5)])
  (begin
    (vector-set! v 0 10)
    (vector-set! v 2 30)
    (+ (vector-ref v 0) (+ (vector-ref v 1) (vector-ref v 2)))))
