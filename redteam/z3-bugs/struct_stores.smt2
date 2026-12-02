; z3 5.4.1: unsat in the default core and with sat.euf=true, yet sat when U has at most two
; elements (two stores then cover U; with U as a 2-constructor datatype z3 answers sat).
; The same chain over plain (Array U Bool) constants, chained_stores.smt2, is answered sat.
; spock impact: P0-K, --symbolic misses repros/smt/p0k_symbolic_cross_check_needs_three.spock
; (three_stores.smt2 is that query reduced: unsat, but sat for |T_0| = 1, 2 and 3).
(declare-sort U 0)
(declare-datatypes ((S 0)) (((mkS (f (Array U Bool))))))
(declare-const s0 S)
(declare-const s1 S)
(declare-const s2 S)
(declare-const k1 U)
(declare-const k2 U)
(assert (= (f s0) ((as const (Array U Bool)) false)))
(assert (= (f s1) (store (f s0) k1 true)))
(assert (= (f s2) (store (f s1) k2 true)))
(assert (= (f s2) ((as const (Array U Bool)) true)))
(check-sat)
