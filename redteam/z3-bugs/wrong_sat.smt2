; z3 5.4.1 answers sat; the query is unsat, and sat.euf=true answers unsat.
; s and t are both empty, q must be 100 and c is 2, so the ite is the empty set { b | y in t }:
; s = that set, and the disequality is false.
(declare-const s (Array Int Bool))
(declare-const t (Array Int Bool))
(declare-const b Int)
(declare-const c Int)
(assert (= s (lambda ((r Int)) (and (<= 0 r) (<= r (- 1))))))
(assert (= t (lambda ((r Int)) (and (<= 0 r) (<= r (- 1))))))
(assert (= b 100))
(assert (= c 2))
(assert (exists ((q Int))
  (and (exists ((sb Int)) (and (or (= sb (- 1)) (= sb 5) (= sb 6)) (= q 100)))
       (not (= s (ite (= q c) s (lambda ((el Int)) (exists ((y Int)) (and (select t y) (= el b))))))))))
(check-sat)
