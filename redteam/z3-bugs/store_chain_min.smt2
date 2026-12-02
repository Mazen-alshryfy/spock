; Filed as Z3Prover/z3#11926 (input 1). Unsat in both cores in every release from 4.8.17 to master
; b343f18; sat when U has 1, 2 or 3 elements (declare it as a datatype to see it). No datatypes:
; a store chain that must cover U, and one tagged disjunction.
(declare-sort U 0)
(declare-const k1 U)
(declare-const k2 U)
(declare-const k3 U)
(declare-const s2 (Array U Bool))
(declare-const s3 (Array U Bool))
(declare-const f Bool)
(declare-const t Int)
(assert (= s2 (store (store ((as const (Array U Bool)) false) k1 true) k2 true)))
(assert (or (and (= t 0) (= s3 (store s2 k3 true)) (not f)) (and (= t 1) (= s2 ((as const (Array U Bool)) true)) (= s3 s2))))
(assert (or f (= s3 ((as const (Array U Bool)) true))))
(check-sat)
