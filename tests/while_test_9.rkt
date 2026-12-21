(let ([x 0])
  (let ([y 0])
    (begin
      (while (< (begin (set! x (+ x 1)) x) 3)
        (set! y (+ y 10)))
      (+ y 22))))
