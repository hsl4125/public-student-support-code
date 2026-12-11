#! /usr/bin/env racket
#lang racket

(require "utilities.rkt")
(require "interp-Lif.rkt")
(require "interp-Cvar.rkt")
(require "interp.rkt")
(require "compiler.rkt")
(debug-level 1)
(AST-output-syntax 'concrete-syntax)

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
(interp-tests "if" #f compiler-passes interp-Lif "if_test" (tests-for "if"))

;; The following tests the final x86 code.
;;(compiler-tests "var" #f compiler-passes "var_test" (tests-for "var"))
