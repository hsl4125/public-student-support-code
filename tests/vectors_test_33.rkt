(let ([v (make-vector 2 7)])
  (let ([i 0])
    (let ([x (vector-ref (begin (set! i (+ i 1)) v) 0)])
      (+ (* i 10) x))))
