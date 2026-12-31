(let ([v (make-vector 2 (make-vector 2 42))])
  (vector-ref (vector-ref v 0) 1))
