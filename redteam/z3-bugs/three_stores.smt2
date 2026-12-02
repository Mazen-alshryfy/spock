; P0-K, reduced by redteam/smt/reduce.py from --symbolic --depth 4 on
; repros/smt/p0k_symbolic_cross_check_needs_three.spock. z3 5.4.1: unsat in both cores; sat
; when T_0 has 1, 2 or 3 elements. spock cross-checks only 1 and 2, and the spec needs 3.
(declare-sort T_0 0)
(declare-datatypes ((T_1 0)) (((mk_T_1 (T_1_f0 (Array T_0 Bool)) (T_1_f1 Bool)))))
(declare-const s_0 T_1)
(assert (= (T_1_f0 s_0) ((as const (Array T_0 Bool)) false)))
(declare-const s_1 T_1)
(declare-const __step_ch_0_d1_b0 T_0)
(assert (= (T_1_f0 s_1) (store (T_1_f0 s_0) __step_ch_0_d1_b0 true)))
(declare-const s_2 T_1)
(declare-const __step_ch_0_d2_b0 T_0)
(assert (= (T_1_f0 s_2) (store (T_1_f0 s_1) __step_ch_0_d2_b0 true)))
(declare-const s_3 T_1)
(declare-const __step_ch_0_d3_b0 T_0)
(assert (= (T_1_f0 s_3) (store (T_1_f0 s_2) __step_ch_0_d3_b0 true)))
(assert (= (T_1_f0 s_3) ((as const (Array T_0 Bool)) true)))
(check-sat)
