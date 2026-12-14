module

public import J2.GD.Jet.Theta

/-! # A rigid cubic from the sixth and seventh Gelfand–Dickey coefficients -/

@[expose] public section
noncomputable section
namespace J2.GD.Jet
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {f g : Polynomial K}
    {a b c p t : K}

private theorem solve (hp : b = a^2/4+p) (ht : c = t+a*p/2) (hn : c ≠ 0)
    (he : p^3 = 6*t^2) (hf : t*(a*t+p^2) = 0) :
    b = 5*a^2/12 ∧ c = a^3/18 := by
  have ht' : t ≠ 0 := by
    intro h
    rw [h] at he ht
    have hh : p = 0 := eq_zero_of_pow_eq_zero (by simpa using he : p^3 = 0)
    simp [hh,hn] at ht
  have h := (mul_eq_zero.mp hf).resolve_left ht'
  have h₁ : a^2 = 6*p := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ht')
    linear_combination (a*t-p^2)*h + p*he
  have h₂ : a*p = -6*t := by
    apply mul_right_cancel₀ ht'
    linear_combination p*h-he
  exact ⟨by linear_combination hp-h₁/6,by linear_combination ht+h₂/6-a*h₁/18⟩

/-- For an input cubic and an output of degree at most five, the two
missing coefficients determine the entire cubic up to scale. -/
theorem cubic_position (h : Jet 6 4 8 f g) (hd : f.natDegree ≤ 3) (hg : g.natDegree ≤ 5)
    (hn : f.coeff 3 ≠ 0) :
    f.coeff 2 = 5*f.coeff 1^2/12 ∧ f.coeff 3 = f.coeff 1^3/18 := by
  let a := f.coeff 1
  let p := f.coeff 2 - a^2/4
  let t := f.coeff 3 - a*p/2
  have hb : f.coeff 2 = a^2/4+p := by unfold p; ring
  have hc : f.coeff 3 = t+a*p/2 := by unfold t; ring
  have h₀ : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,h.value]
  have h₁ := h.recurrence 1 (by decide)
  have h₂ := h.recurrence 2 (by decide)
  have h₃ := h.recurrence 3 (by decide)
  have h₄ := h.recurrence 4 (by decide)
  have h₅ := h.recurrence 5 (by decide)
  have h₆ := h.recurrence 6 (by decide)
  have h₇ := h.recurrence 7 (by decide)
  have hF (i : ℕ) (hi : 3 < i) : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  have hG (i : ℕ) (hi : 5 < i) : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)
  norm_num [Finset.sum_range_succ,h₀,hb,hc,hF,hG,show f.coeff 1 = a from rfl]
    at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have g₁ : g.coeff 1 = 3*a/2 := by linear_combination h₁/4
  rw [g₁] at h₂ h₃ h₄
  have g₂ : g.coeff 2 = 3*(a^2+2*p)/4 := by linear_combination h₂/8
  rw [g₂] at h₃ h₄ h₅
  have g₃ : g.coeff 3 = (a^3+12*a*p+12*t)/8 := by linear_combination h₃/12
  rw [g₃] at h₄ h₆
  have g₄ : g.coeff 4 = 3*(a^2*p+2*a*t+p^2)/8 := by linear_combination h₄/16
  rw [g₄] at h₅ h₆ h₇
  have g₅ : g.coeff 5 = 3*p*(a*p+4*t)/16 := by linear_combination h₅/20
  rw [g₅] at h₆ h₇
  have he : p^3 = 6*t^2 := by linear_combination 2*h₆/3
  exact solve hb hc hn he (by linear_combination 4*h₇/21-3*a*he/14)

end J2.GD.Jet
