module

public import J2.TwoHundred.Seven.Model

/-! # Normalize the two constant coefficients before specialization -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven
open Polynomial

variable {K : Type*} [Field K] {f g p q t u : Polynomial K} {d c b κ α β : K}

theorem Constraints.scale (h : Constraints f p t d c b) (a : K) :
    Constraints (C a*f) (C a*p) (C a*t) d c b := by
  constructor <;> simp only [coeff_C_mul]
  · rw [h.p0]; ring
  · rw [h.first]; ring
  · rw [h.t0]; ring
  · rw [h.t1]; ring
  · rw [h.t2]; ring
  · rw [h.t3]; ring

theorem Model.scale (h : Model f g p q t u d c b κ) (ha : α ≠ 0) (hb : β ≠ 0) :
    Model (C α*f) (C β*g) (C α*p) (C β*q) (C α*t) (C β*u) d c b (α*β*κ) := by
  refine ⟨⟨?_,?_,?_⟩,h.test.scale α,?_,?_,?_,?_,(natDegree_C_mul_le ..).trans h.dp,
    (natDegree_C_mul_le ..).trans h.dq,(natDegree_C_mul_le ..).trans h.dt,
    (natDegree_C_mul_le ..).trans h.du,h.bn,mul_ne_zero (mul_ne_zero ha hb) h.kn⟩
  · simp only [derivative_mul,derivative_C,zero_mul,zero_add,map_mul]
    linear_combination C α*C β*h.corner
  · have hl := h.first
    simp only [linear,derivative_mul,derivative_C,zero_mul,zero_add] at hl ⊢
    linear_combination C α*C β*hl
  · have hl := h.second
    simp only [linear,interaction,derivative_mul,derivative_C,zero_mul,zero_add,map_mul] at hl ⊢
    linear_combination C α*C β*hl
  · rw [coeff_C_mul]
    exact mul_ne_zero ha h.f0
  · rw [coeff_C_mul]
    exact mul_ne_zero hb h.g0
  · rw [natDegree_C_mul ha,h.df]
  · rw [natDegree_C_mul hb,h.dg]

theorem Model.normalized (h : Model f g p q t u d c b κ) :
    ∃ F G P Q T U k, Model F G P Q T U d c b k ∧ F.coeff 0 = 1 ∧ G.coeff 0 = 1 := by
  refine ⟨_,_,_,_,_,_,_,h.scale (inv_ne_zero h.f0) (inv_ne_zero h.g0),?_,?_⟩
  · rw [coeff_C_mul,inv_mul_cancel₀ h.f0]
  · rw [coeff_C_mul,inv_mul_cancel₀ h.g0]

end J2.TwoHundred.Seven
