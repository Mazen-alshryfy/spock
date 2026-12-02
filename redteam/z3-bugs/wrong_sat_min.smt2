; Filed as Z3Prover/z3#11929: wrong_sat.smt2 reduced. The default core answers sat since 5.3.0
; (4.12.6 to 5.1.0: unsat, correct); sat.euf=true answers unsat. s and t are empty, so the
; disequality is false for every q.
(declare-const s (Array Int Bool))
(declare-const t (Array Int Bool))
(declare-const b Int)
(declare-const c Int)
(assert (= s (lambda ((r Int)) (and (<= 0 r) (<= r (- 1))))))
(assert (= t (lambda ((r Int)) (and (<= 0 r) (<= r (- 1))))))
(assert (exists ((q Int)) (not (= s (ite (= q c) s (lambda ((el Int)) (exists ((y Int)) (and (select t y) (= el b)))))))))
(check-sat)
