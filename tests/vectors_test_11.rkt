(let ([v (vector 1 2 3 4)])
  (let ([x (read)])
    (+ x (vector-ref v 2))))
