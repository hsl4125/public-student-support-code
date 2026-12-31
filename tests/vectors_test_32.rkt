(let ([v (make-vector 2 0)])
  (let ([i 0])
    (let ([x (vector-ref v (begin (set! i (+ i 1)) 0))])
      (+ (* i 10) x))))
