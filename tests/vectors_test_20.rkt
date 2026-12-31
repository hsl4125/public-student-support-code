(let ([v (make-vector 1 (make-vector 2 0))])
  (+ 40 (vector-length (vector-ref v 0))))
