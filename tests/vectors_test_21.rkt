(let ([v (make-vector 1 (make-vector 2 0))])
  (begin
    (vector-set! (vector-ref v 0) 1 42)
    (vector-ref (vector-ref v 0) 1)))
