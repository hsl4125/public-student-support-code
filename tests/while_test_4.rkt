(let ([y 0])
  (let ([x 1])
    (begin
      (let ([z 42])
        (set! y z))
      y)))
