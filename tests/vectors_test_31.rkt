(let ([v (make-vector 1 (make-vector 2 0))])
  (vector-ref (vector-ref v 2) 0))
