(let ([v (vector (make-vector 2 42))])
  (vector-ref (vector-ref v 0) 1))
