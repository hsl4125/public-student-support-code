(let ([t (vector #t #f (vector 42 7))])
  (if (vector-ref t 1)
      0
      (+ (vector-length (vector-ref t 2)) 40)))
