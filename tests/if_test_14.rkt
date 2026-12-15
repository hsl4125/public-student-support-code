(let ([b1 (< 1 2)])
  (let ([b2 (<= 2 2)])
    (let ([b3 (> 3 2)])
      (let ([b4 (>= 3 3)])
        (let ([b5 (eq? 4 4)])
          (if (and b1 (and b2 (and b3 (and b4 b5))))
              42
              0))))))
