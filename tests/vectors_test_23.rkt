(let ([v (make-vector 1 (make-vector 1 0))])
  (begin
    (vector-set! v 0 (vector-ref v 0))
    (+ 42 (vector-ref (vector-ref v 0) 0))))
