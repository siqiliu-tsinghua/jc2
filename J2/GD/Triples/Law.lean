module

public import J2.GD.Triples.Factor
public import J2.Poles.Triple
public import J2.Poles.Face

/-! # A common quadratic equation for the fifth powers of the individual residues -/

@[expose] public section
noncomputable section
namespace J2.GD.Triples
open Polynomial

open Poles Residue

variable {K : Type*} [Field K] {A L H f : Polynomial K}
  {x y z c v J a b d : K}

def Mark (J a : K) : Prop := 3*J^2 + 60*J*a + 100*a^2 = 0

def Law (J : K) (A L : Polynomial K) (z v : K) : Prop :=
  eval z L ≠ 0 ∧ ∃ a : K, Mark J a ∧ a * (eval z L)^2 = (eval z (derivative A))^4 * v^5

variable [CharZero K]

theorem Mark.ne (ha : Mark J a) (hj : J ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact mul_ne_zero (by norm_num : (3:K) ≠ 0) (pow_ne_zero 2 hj) (by simpa [Mark] using ha)

theorem Mark.cases (ha : Mark J a) (hb : Mark J b) :
    b = a ∨ b^2 - 10*a*b + a^2 = 0 := by
  by_cases h : b = a
  · exact .inl h
  have ht : 60*J+100*(a+b) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    unfold Mark at *
    linear_combination hb - ha
  right
  unfold Mark at ha
  linear_combination 3/25*ha - (3*J/500 + (11*a-b)/100)*ht

theorem Mark.two (ha : Mark J a) (hb : Mark J b) (hd : Mark J d) :
    a = b ∨ a = d ∨ b = d := by
  by_cases h : a = b
  · exact .inl h
  by_cases k : a = d
  · exact .inr (.inl k)
  have ht : 60*J+100*(a+b) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    unfold Mark at *
    linear_combination ha - hb
  have hu : 60*J+100*(a+d) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr k)
    unfold Mark at *
    linear_combination ha - hd
  right; right
  linear_combination (ht-hu)/100

omit [CharZero K] in
theorem law (h : Relation A H L c) (hc : c ≠ 0) (hz : A.IsRoot z)
    (hv : TripleLaw J ((eval z (derivative A))^3 * H.eval z) v) :
    Law (25*J/c^2) A L z v := by
  have he := h.value hz
  refine ⟨right_ne_zero_of_mul (he.trans_ne hc),
    25*((eval z (derivative A))^3 * H.eval z)^2*v^5 / c^2,?_,?_⟩
  · unfold Mark
    unfold TripleLaw at hv
    field_simp
    linear_combination 625*hv
  · field_simp
    rw [← he]
    ring

theorem at_triple [IsAlgClosed K] {P Q : Plane K}
    (h : Poles.Face 3 4 4 3 12 P Q f J)
    (he : f = A^3 * H) (hr : Relation A H L c) (hc : c ≠ 0)
    (hz : A.IsRoot z) (hn : f.rootMultiplicity z = 3)
    (hv : Value (center z P) (center z Q) 9 40 5 v) :
    Law (25*J/c^2) A L z v := by
  apply law hr hc hz
  obtain ⟨G,hG⟩ := dvd_iff_isRoot.mpr hz
  have hd : (derivative A).eval z = G.eval z := by simp [hG,derivative_mul]
  have hg : f = (X-C z)^3 * (G^3*H) := by rw [he,hG]; ring
  have ht := (hr.value hz).trans_ne hc
  have hu : eval z (G^3*H) ≠ 0 := by
    rw [eval_mul,eval_pow,← hd]
    exact mul_ne_zero (pow_ne_zero 3 (right_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul ht)))) (right_ne_zero_of_mul (left_ne_zero_of_mul ht))
  have hh := triple_value (h.chart hn (by decide)) h.first h.second (h.centered z)
    (by decide) rfl rfl (by decide +kernel) (by decide) hg hu hv
  rwa [eval_mul,eval_pow,← hd] at hh

end J2.GD.Triples
