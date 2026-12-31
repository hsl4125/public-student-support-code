(let ([v (make-vector 1 (vector 42 0))])
  (vector-ref (vector-ref v 0) 0))
