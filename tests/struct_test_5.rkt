(struct counter ([n : Integer]) #:mutable)

(let ([c (counter 0)])
  (let ([_ (set-counter-n! c 4)])
    (let ([_ (set-counter-n! c (+ (counter-n c) 3))])
      (counter-n c))))
