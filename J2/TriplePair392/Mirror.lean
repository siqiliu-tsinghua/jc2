module

public import J2.TriplePair392.Same
public import J2.TriplePair392.Last

/-! # Symmetry through the first four layers -/

@[expose] public section
noncomputable section
namespace J2.TriplePair392
open scoped Classical

variable {K : Type*} [Field K] {x y z u v w r s a b c d t κ η : K}

structure Face (p q : Row K) : Prop where
  p7_1 : p 7 (-1) = p 7 1
  p4_2 : p 4 (-2) = p 4 2
  p1_3 : p 1 (-3) = p 1 3
  q11_1 : q 11 (-1) = q 11 1
  q8_2 : q 8 (-2) = q 8 2
  q5_3 : q 5 (-3) = q 5 3
  q2_4 : q 2 (-4) = q 2 4
  p5_1 : p 5 (-1) = p 5 1
  p2_2 : p 2 (-2) = p 2 2
  q9_1 : q 9 (-1) = q 9 1
  q6_2 : q 6 (-2) = q 6 2
  q3_3 : q 3 (-3) = q 3 3
  q0_4 : q 0 (-4) = q 0 4
  p3_1 : p 3 (-1) = p 3 1
  p0_2 : p 0 (-2) = p 0 2
  q7_1 : q 7 (-1) = q 7 1
  q4_2 : q 4 (-2) = q 4 2
  q1_3 : q 1 (-3) = q 1 3
  p1_1 : p 1 (-1) = p 1 1
  q5_1 : q 5 (-1) = q 5 1
  q2_2 : q 2 (-2) = q 2 2

variable {p q : Row K}

private theorem undo (hu : u ≠ 0) {r : Row K} {i : ℕ} {j : ℤ}
    (he : weight u⁻¹ (reflect r) i j = weight u⁻¹ r i j) :
    r i (-j) = r i j :=
  mul_right_cancel₀ (zpow_ne_zero j (inv_ne_zero hu)) he

variable [CharZero K]

theorem Edge.face (e : Edge p q κ (-7*κ))
    (g : Edge (reflect p) (reflect q) κ (-7*κ)) : Face p q := by
  obtain ⟨u,hu,a,b⟩ := e.axis
  obtain ⟨v,hv,c,d⟩ := g.axis
  obtain ⟨x,h,hx⟩ := e.normalize hu a c d
  obtain ⟨y,k,hy⟩ := g.normalize hv c (by simpa [reflect] using a)
    (by simpa [reflect] using b)
  have hp : ∀ i, weight u⁻¹ p i 0 = weight v⁻¹ (reflect p) i 0 := by
    simp [weight,reflect]
  have hq : ∀ i, weight u⁻¹ q i 0 = weight v⁻¹ (reflect q) i 0 := by
    simp [weight,reflect]
  have exy := h.same_root k hu hp hq
  subst y
  have euv := h.same_scale k hu (hx.symm.trans hy) hp hq
  subst v
  have n := h.next k (hp 8) (hp 6) (hq 10)
  have m := h.diff k (hp 8) (hp 6) (hq 10)
  constructor
  · apply undo hu
    exact (k.pa).trans h.pa.symm
  · apply undo hu
    exact (k.pb).trans h.pb.symm
  · apply undo hu
    exact (k.pc).trans h.pc.symm
  · apply undo hu
    exact (k.qa).trans h.qa.symm
  · apply undo hu
    exact (k.qb).trans h.qb.symm
  · apply undo hu
    exact (k.qc).trans h.qc.symm
  · apply undo hu
    exact (k.qd).trans h.qd.symm
  · apply undo hu
    exact k.first.get1 |>.trans (h.first.get1).symm
  · apply undo hu
    exact k.first.get2 |>.trans (h.first.get2).symm
  · apply undo hu
    exact k.first.get4 |>.trans (h.first.get4).symm
  · apply undo hu
    exact k.first.get5 |>.trans (h.first.get5).symm
  · apply undo hu
    exact k.first.get6 |>.trans (h.first.get6).symm
  · apply undo hu
    exact k.first.get7 |>.trans (h.first.get7).symm
  · apply undo hu
    exact (sub_eq_zero.mp n.get1).symm
  · apply undo hu
    exact (sub_eq_zero.mp n.get2).symm
  · apply undo hu
    exact (sub_eq_zero.mp n.get3).symm
  · apply undo hu
    exact (sub_eq_zero.mp n.get4).symm
  · apply undo hu
    exact (sub_eq_zero.mp n.get5).symm
  · apply undo hu
    exact (sub_eq_zero.mp (by simpa using m.get3)).symm
  · apply undo hu
    exact (sub_eq_zero.mp (by simpa using m.get4)).symm
  · apply undo hu
    exact (sub_eq_zero.mp (by simpa using m.get5)).symm

def EvenRow (s : List Site) (p : Row K) : Prop :=
  ∀ a ∈ s, p a.1 (-a.2) = p a.1 a.2

set_option maxHeartbeats 1100000 in
theorem Edge.symmetry (e : Edge p q κ (-7*κ))
    (g : Edge (reflect p) (reflect q) κ (-7*κ)) :
    EvenRow grid10 p ∧ EvenRow grid14 q := by
  have h := e.face g
  have z1 : q 3 (-1) = q 3 1 := by
    have a := e.eq12_1
    have b := g.eq12_1
    simp only [reflect,neg_neg,neg_zero,h.p7_1, h.p4_2, h.q11_1, h.q8_2, h.p5_1, h.p2_2, h.q9_1, h.q6_2, h.p3_1, h.q7_1, h.p1_1, h.q5_1] at a b
    linear_combination (b - a)/10
  have z2 : q 1 (-1) = q 1 1 := by
    have a := e.eq10_1
    have b := g.eq10_1
    simp only [reflect,neg_neg,neg_zero,h.p7_1, h.p4_2, h.q11_1, h.q8_2, h.p5_1, h.p2_2, h.q9_1, h.q6_2, h.p3_1, h.p0_2, h.q7_1, h.q4_2,
      h.p1_1, h.q5_1, z1] at a b
    linear_combination (b - a)/10
  have z3 : q 0 (-2) = q 0 2 := by
    have a := e.eq9_2
    have b := g.eq9_2
    simp only [reflect,neg_neg,neg_zero,h.p7_1, h.p4_2, h.p1_3, h.q8_2, h.q5_3, h.p5_1, h.p2_2, h.q9_1, h.q6_2, h.q3_3, h.p3_1, h.p0_2,
      h.q7_1, h.q4_2, h.p1_1, h.q2_2, z1] at a b
    linear_combination (b - a)/20
  constructor
  · intro s hs
    simp only [grid10,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [neg_zero,neg_neg,h.p7_1, h.p4_2, h.p1_3, h.p5_1, h.p2_2, h.p3_1, h.p0_2, h.p1_1]
  · intro s hs
    simp only [grid14,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [neg_zero,neg_neg,h.q11_1, h.q8_2, h.q5_3, h.q2_4, h.q9_1, h.q6_2, h.q3_3, h.q0_4, h.q7_1, h.q4_2, h.q1_3, h.q5_1,
      h.q2_2, z1, z2, z3]

end J2.TriplePair392
