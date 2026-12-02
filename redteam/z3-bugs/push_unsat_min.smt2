; Filed as Z3Prover/z3#11928: push_unsat.smt2 reduced. Unsat in both cores with the (push 1);
; without it the default core answers sat (correct) since 5.3.0, unsat before. Sat with U = {c}.
(declare-sort U 0)
(declare-datatypes ((O 0)) ((none (some (val U)))))
(declare-datatypes ((St 0)) (((mk (set (Array U Bool)) (opt O)))))
(declare-const c U)
(push 1)
(declare-const s St)
(assert (= s (mk ((as const (Array U Bool)) true) (some c))))
(assert (not (exists ((q U)) (not (= (set s) (store ((as const (Array U Bool)) false) q true))))))
(check-sat)
