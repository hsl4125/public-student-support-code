#lang racket

(require "interp-Lvecof-prime.rkt")
(require "compiler.rkt")
(require "utilities.rkt")

(provide interp-Lstruct)

(define (interp-Lstruct p)
  (interp-Lvecof-prime (desugar-struct p)))
