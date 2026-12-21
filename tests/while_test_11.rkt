(let ([n (read)])
  (let ([sum 0])
    (begin
      (while (> n 0)
        (begin
          (set! sum (+ sum n))
          (set! n (- n 1))))
      sum)))
