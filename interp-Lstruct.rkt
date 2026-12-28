#lang racket

(require "interp-Lvec-prime.rkt")
(require "compiler.rkt")
(require "utilities.rkt")

(provide interp-Lstruct)

(define (interp-Lstruct p)
  (interp-Lvec-prime (desugar-struct p)))
