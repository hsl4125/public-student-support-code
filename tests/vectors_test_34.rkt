(let ([v (make-vector 2 0)])
    (let ([i 0])
      (let ([_ (vector-set! v
                            (begin (set! i (+ i 1)) 1)
                            (begin (set! i (+ i 10)) 7))])
        (- (+ (* i 10) (vector-ref v 1))75))))
