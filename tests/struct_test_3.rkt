(struct point ([x : Integer] [y : Integer]) #:mutable)

(let ([p (point 1 2)])
  (let ([_ (set-point-y! p 10)])
    (+ (point-x p) (point-y p))))
