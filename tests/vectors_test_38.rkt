(let ([n (+ 1 2)])
  (let ([v (make-vector n 7)])
    (+ (vector-length v) (vector-ref v 0))))
