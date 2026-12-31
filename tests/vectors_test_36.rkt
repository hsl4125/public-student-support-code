(let ([n (+ 1 2)])
  (let ([a (make-vector n 7)])
    (+ (vector-length a) (vector-ref a 0))))
