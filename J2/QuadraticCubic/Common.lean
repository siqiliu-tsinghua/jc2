module

public import J2.QuadraticCubic.Orders

/-! # A common zero cannot have multiplicity one or two -/

@[expose] public section
noncomputable section
namespace J2.QuadraticCubic.Rows
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {A b c B e f j : Polynomial K} {J z u : K}
  (h : Rows A b c B e f j J)
include h

theorem common_first (ha : A.eval z = 0) (hz : b.eval z = 0) :
    (derivative b).eval z = 0 := by
  have h₀ := congrArg (eval z) h.top
  have h₁ := congrArg (eval z) h.one
  have h₂ := congrArg (eval z) h.two
  have h₃ := congrArg (eval z) h.three
  have h₄ := congrArg (eval z) h.four
  norm_num [ha,hz] at h₀ h₁ h₂ h₃ h₄
  have hB : B.eval z ≠ 0 := fun he => h.source (by rw [← h₀,he]; ring)
  by_cases he : e.eval z = 0
  · apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (3:K) ≠ 0) hB)
    rw [he] at h₁
    linear_combination -h₁
  by_cases hf : f.eval z = 0
  · rw [hf] at h₃ h₂
    have hc : (derivative c).eval z = 0 := by
      apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) he)
      linear_combination -h₃
    rw [hc] at h₂
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) he)
    linear_combination -h₂
  have hc := h₄.resolve_right hf
  rw [hc] at h₃
  apply mul_right_cancel₀ hf
  linear_combination -h₃

theorem common (hb : b ≠ 0) (ha : A.eval z = 0) (hz : b.eval z = 0) :
    2 < b.rootMultiplicity z := by
  have h₁ := h.common_first ha hz
  have h₀ := congrArg (eval z) h.top
  norm_num [ha] at h₀
  have hd : (derivative A).eval z ≠ 0 := fun he => h.source (by rw [← h₀,he]; ring)
  have hn : (N A b B e).eval z = 0 := by simp [N,hz,ha]
  have ht := congrArg derivative h.shift_three
  have hv := congrArg (eval z) ht
  simp only [derivative_sub,derivative_mul,derivative_C,derivative_ofNat,eval_mul,
    eval_sub,eval_add,eval_zero,ha,hn,h₁,eval_ofNat] at hv
  have hn' : (derivative (N A b B e)).eval z = 0 := by
    apply mul_right_cancel₀ hd
    linear_combination hv
  have hw := congrArg (eval z) (congrArg derivative ht)
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_C,derivative_ofNat,
    map_zero,eval_mul,eval_sub,eval_add,eval_zero,ha,hn,hn',eval_C,eval_ofNat] at hw
  have h₂ : (derivative (derivative b)).eval z = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:K) ≠ 0) h.source)
    linear_combination -hw
  apply lt_rootMultiplicity_of_isRoot_iterate_derivative hb
  intro m hm
  interval_cases m
  · exact hz
  · exact h₁
  · exact h₂

variable [IsAlgClosed K]

theorem proportional (hb : b ≠ 0) (hc : derivative c ≠ 0)
    (hd : (derivative c).natDegree ≤ b.natDegree) :
    ∃ u : K, u ≠ 0 ∧ derivative c = C u*b := by
  have ht : b ∣ derivative c := by
    apply GD.dvd_of_orders hb
    intro x
    have h₁ := h.order_c hb hc x
    have h₂ := h.simple x
    by_cases hz : b.IsRoot x
    · have h₃ := (rootMultiplicity_pos hb).mpr hz
      by_cases ha : A.IsRoot x
      · have := h.common hb ha hz
        omega
      rw [rootMultiplicity_eq_zero ha] at h₁
      omega
    rw [rootMultiplicity_eq_zero hz]; omega
  obtain ⟨p,hp⟩ := ht
  have hn := right_ne_zero_of_mul (hp.symm.trans_ne hc)
  rw [hp,natDegree_mul hb hn] at hd
  have he := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
  exact ⟨_,C_ne_zero.mp (he.symm.trans_ne hn),by rw [hp,← he,mul_comm]⟩

omit [IsAlgClosed K] in
theorem regular (hb : b ≠ 0) (hu : u ≠ 0) (he : derivative c = C u*b)
    (hz : b.eval z = 0) : A.eval z ≠ 0 ∧ b.rootMultiplicity z = 1 := by
  have ht := mul_ne_zero (C_ne_zero.mpr hu) hb
  have ho := h.order_c hb (he.trans_ne ht) z
  rw [he,rootMultiplicity_mul ht,rootMultiplicity_C] at ho
  have hw := h.simple z
  have hn : A.eval z ≠ 0 := by
    intro ha
    have := h.common hb ha hz
    omega
  rw [rootMultiplicity_eq_zero hn] at ho
  have := (rootMultiplicity_pos hb).mpr (show b.IsRoot z from hz)
  exact ⟨hn,by omega⟩

end J2.QuadraticCubic.Rows
