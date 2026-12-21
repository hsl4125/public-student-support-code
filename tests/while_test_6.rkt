(let ([x 10])
  (let ([y 0])
    (begin
      (while (< x 0)
        (set! y 1))
      (+ y 42))))
