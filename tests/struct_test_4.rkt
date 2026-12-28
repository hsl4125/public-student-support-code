(struct box ([value : (Vector Integer Integer)]) #:mutable)

(let ([v (vector 3 4)])
  (let ([b (box v)])
    (+ (vector-ref (box-value b) 0)
       (vector-ref (box-value b) 1))))
