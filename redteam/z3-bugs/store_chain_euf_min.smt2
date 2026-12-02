; Filed as Z3Prover/z3#11926 (input 3). sat.euf=true answers unsat in every release; the default
; core answers sat (correct) since 5.3.0. Sat when U has 1 or 2 elements.
(declare-sort U 0)
(declare-const k1 U)
(declare-const k2 U)
(declare-const s1 (Array U Bool))
(declare-const s2 (Array U Bool))
(declare-const f Bool)
(assert (= s1 (store ((as const (Array U Bool)) false) k1 true)))
(assert (or (and (= s2 (store s1 k2 true)) (not f)) (and (= s1 ((as const (Array U Bool)) true)) (= s2 s1))))
(assert (or f (= s2 ((as const (Array U Bool)) true))))
(check-sat)
