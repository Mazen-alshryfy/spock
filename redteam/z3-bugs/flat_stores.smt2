; z3 5.4.1: unsat in the default core and with sat.euf=true; sat when T_0 has 1, 2 or 3
; elements. No datatypes: plain (Array T_0 Bool) constants, chained stores and one
; disjunction. Reduced from repros/smt/p0k_symbolic_cross_check_needs_three.spock with the
; state record flattened, so flattening spock's state alone doesn't avoid the bug.
(declare-sort T_0 0)
(declare-const s_0_f0 (Array T_0 Bool))
(declare-const s_0_f1 Bool)
(assert (and (= s_0_f0 ((as const (Array T_0 Bool)) false)) (= s_0_f1 false)))
(declare-const s_1_f0 (Array T_0 Bool))
(declare-const s_1_f1 Bool)
(declare-const __step_ch_0_d1_b0 T_0)
(assert (and (= s_1_f0 (store s_0_f0 __step_ch_0_d1_b0 true)) (= s_1_f1 s_0_f1)))
(declare-const s_2_f0 (Array T_0 Bool))
(declare-const s_2_f1 Bool)
(declare-const __step_ch_0_d2_b0 T_0)
(assert (and (= s_2_f0 (store s_1_f0 __step_ch_0_d2_b0 true)) (= s_2_f1 s_1_f1)))
(declare-const s_3_f0 (Array T_0 Bool))
(declare-const s_3_f1 Bool)
(declare-const act_3 Int)
(declare-const __step_ch_0_d3_b0 T_0)
(assert (or (and (= act_3 0) true (and (= s_3_f0 (store s_2_f0 __step_ch_0_d3_b0 true)) (= s_3_f1 s_2_f1))) (and (= act_3 1) (= s_2_f0 ((as const (Array T_0 Bool)) true)) (= s_3_f0 s_2_f0))))
(assert (or s_3_f1 (= s_3_f0 ((as const (Array T_0 Bool)) true))))
(check-sat)
