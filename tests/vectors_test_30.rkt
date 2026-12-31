(let ([v (make-vector 2 (make-vector 2 0))])
  (vector-ref (vector-ref v 0) 2))
