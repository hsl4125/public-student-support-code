(let ([root (vector 40 2)])
  (let ([i 0])
    (begin
      (while (< i 3000)
        (let ([tmp (vector i 1)])
          (set! i (+ i 1))))
      (+ (vector-ref root 0) (vector-ref root 1)))))
