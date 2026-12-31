#! /usr/bin/env racket
#lang racket

(require "utilities.rkt")
(require "type-check-Lstruct.rkt")
(require "interp-Lstruct.rkt")
(require "compiler.rkt")
(debug-level 1)
;;(AST-output-syntax 'concrete-syntax)

;; all the files in the tests/ directory with extension ".rkt".
(define all-tests
  (map (lambda (p) (car (string-split (path->string p) ".")))
       (filter (lambda (p)
                 (string=? (cadr (string-split (path->string p) ".")) "rkt"))
               (directory-list (build-path (current-directory) "tests")))))

(define (tests-for r)
  (map (lambda (p)
         (caddr (string-split p "_")))
       (filter
         (lambda (p)
           (string=? r (car (string-split p "_"))))
         all-tests)))

;; The following tests the intermediate-language outputs of the passes.
(interp-tests "vectors" type-check-Lstruct compiler-passes interp-Lstruct "vectors_test" (tests-for "vectors"))

;; The following tests the final x86 code.
(compiler-tests "vectors" type-check-Lstruct compiler-passes "vectors_test" (tests-for "vectors"))
