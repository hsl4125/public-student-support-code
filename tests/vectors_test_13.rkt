(let ([v (vector 0 0 0 0 0)])
  (let ([i 0])
    (let ([sum 0])
      (begin
        (while (< i 5)
          (begin
            (let ([_ (vector-set! v 0 (+ (vector-ref v 0) 1))])
              (set! sum (+ sum (vector-ref v 0))))
            (set! i (+ i 1))))
        sum))))
