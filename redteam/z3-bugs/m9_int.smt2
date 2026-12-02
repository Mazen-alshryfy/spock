(declare-datatypes ((S 0)) (((mkS (f0 (Array Bool Bool)) (f2 Bool)))))
(declare-const s1 S)
(assert (or (and true
                 (= s1 (mkS (store (store ((as const (Array Bool Bool)) false) true true) false true) false)))
            (= s1 (mkS ((as const (Array Bool Bool)) true) true))))
(assert (not (f2 s1)))
(check-sat)
