(struct point ([x : Integer] [y : Integer]) #:mutable)

(let ([p (point 5 9)])
  (+ (point-x p) (point-y p)))
