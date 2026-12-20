module

public import J2.TriplePair392.Linear1
public import J2.TriplePair392.Linear2
public import J2.TriplePair392.Linear3
public import J2.TriplePair392.One
public import J2.TriplePair392.Two
public import J2.TriplePair392.Three

/-! # Applying the three systems to the two ends -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open scoped Classical

variable {K : Type*} [Field K] {x y z u v w r s a b c d t κ η : K}

variable {p q p' q' : Row K}

set_option maxHeartbeats 750000 in
theorem EndData.first (h : EndData p q x u v) :
    Lin1 x (p 5 1) (p 2 2) (q 12 0) (q 9 1) (q 6 2) (q 3 3) (q 0 4) (p 8 0) := by
  have a1 := h.eq18_1
  have a2 := h.eq15_2
  have a3 := h.eq12_3
  have a4 := h.eq9_4
  have a5 := h.eq6_5
  have a6 := h.eq3_6
  have a7 := h.eq0_7
  simp only [h.pa, h.pb, h.pc, h.qa, h.qb, h.qc, h.qd] at a1 a2 a3 a4 a5 a6 a7
  refine ⟨h.root,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination a1
  · linear_combination a2
  · linear_combination a3
  · linear_combination a4
  · linear_combination a5
  · linear_combination a6
  · linear_combination a7

variable [CharZero K]

set_option maxHeartbeats 750000 in
theorem EndData.next (h : EndData p q x u v) (k : EndData p' q' x v u)
    (ha : p 8 0 = p' 8 0) (hb : p 6 0 = p' 6 0) (hc : q 10 0 = q' 10 0) :
    Lin2 x (p 3 1 - p' 3 1) (p 0 2 - p' 0 2) (q 7 1 - q' 7 1) (q 4 2 - q' 4 2) (q 1 3 - q' 1 3) := by
  have a1 := h.eq16_1
  have a2 := h.eq13_2
  have a3 := h.eq10_3
  have a4 := h.eq7_4
  have a5 := h.eq4_5
  have b1 := k.eq16_1
  have b2 := k.eq13_2
  have b3 := k.eq10_3
  have b4 := k.eq7_4
  have b5 := k.eq4_5
  simp only [h.pa, h.pb, h.pc, h.qa, h.qb, h.qc, h.qd, h.first.get1, h.first.get2, h.first.get3,
    h.first.get4, h.first.get5, h.first.get6, h.first.get7, k.pa, k.pb, k.pc, k.qa, k.qb,
    k.qc, k.qd, k.first.get1, k.first.get2, k.first.get3, k.first.get4, k.first.get5,
    k.first.get6, k.first.get7, ha, hb, hc] at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  refine ⟨h.root,?_,?_,?_,?_,?_⟩
  · linear_combination a1 - b1
  · linear_combination a2 - b2
  · linear_combination a3 - b3
  · linear_combination a4 - b4
  · linear_combination a5 - b5

set_option maxHeartbeats 750000 in
theorem EndData.flat (h : EndData p q x u v) (ha : p 8 0 = 0) :
    Lin3 x (p 4 0) (q 8 0) (p 1 1) (q 5 1) (q 2 2) (u^2) (u*v) := by
  have a1 := h.eq14_1
  have a2 := h.eq11_2
  have a3 := h.eq8_3
  have a4 := h.eq5_4
  have a5 := h.eq2_5
  simp only [h.pa, h.pb, h.pc, h.qa, h.qb, h.qc, h.qd, h.pm, h.qm, h.first.get1, h.first.get2,
    h.first.get3, h.first.get4, h.first.get5, h.first.get6, h.first.get7, ha, mul_zero] at a1 a2 a3 a4 a5
  refine ⟨h.root,?_,?_,?_,?_,?_⟩
  · linear_combination a1
  · linear_combination a2
  · linear_combination a3
  · linear_combination a4
  · linear_combination a5

set_option maxHeartbeats 750000 in
theorem EndData.diff (h : EndData p q x u v) (k : EndData p' q' x v u)
    (ha : p 8 0 = p' 8 0) (hb : p 6 0 = p' 6 0) (hc : q 10 0 = q' 10 0) :
    Lin3 x (p 4 0 - p' 4 0) (q 8 0 - q' 8 0) (p 1 1 - p' 1 1) (q 5 1 - q' 5 1) (q 2 2 - q' 2 2) (u^2 - v^2) 0 := by
  have e := h.next k ha hb hc
  have a1 := h.eq14_1
  have a2 := h.eq11_2
  have a3 := h.eq8_3
  have a4 := h.eq5_4
  have a5 := h.eq2_5
  have b1 := k.eq14_1
  have b2 := k.eq11_2
  have b3 := k.eq8_3
  have b4 := k.eq5_4
  have b5 := k.eq2_5
  simp only [h.pa, h.pb, h.pc, h.qa, h.qb, h.qc, h.qd, h.pm, h.qm, h.first.get1, h.first.get2,
    h.first.get3, h.first.get4, h.first.get5, h.first.get6, h.first.get7, k.pa, k.pb,
    k.pc, k.qa, k.qb, k.qc, k.qd, k.pm, k.qm, k.first.get1, k.first.get2, k.first.get3,
    k.first.get4, k.first.get5, k.first.get6, k.first.get7, ha, hb, hc,
    sub_eq_zero.mp e.get1, sub_eq_zero.mp e.get2, sub_eq_zero.mp e.get3,
    sub_eq_zero.mp e.get4, sub_eq_zero.mp e.get5] at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  refine ⟨h.root,?_,?_,?_,?_,?_⟩
  · linear_combination a1 - b1
  · linear_combination a2 - b2
  · linear_combination a3 - b3
  · linear_combination a4 - b4
  · linear_combination a5 - b5

end J2.TriplePair392
