(let ([v (make-vector 1 (make-vector 2 42))])
  (vector-ref (vector-ref v 0)
              (- (vector-length (vector-ref v 0)) 1)))
