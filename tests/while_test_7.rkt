(let ([i 0])
  (let ([sum 0])
    (begin
      (while (< i 3)
        (begin
          (set! sum (+ sum (read)))
          (set! i (+ i 1))))
      sum)))
