(struct point ([x : Integer] [y : Integer]) #:mutable)

(let ([pt (point 7 12)])
    (let ([_ (set-point-x! pt 42)])
        (point-x pt)))
