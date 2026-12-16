module

public import J2.GD.Terminal
public import J2.GD.Jet.Quadratic

/-! # The fivefold terminal angle at denominator three -/

@[expose] public section
noncomputable section
namespace J2.GD.Quint23
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {f g : K[X]} {L a : K}

set_option maxHeartbeats 1000000 in
/-- The polynomial pair at denominator three has just one nonzero scale. -/
theorem normalized (hf : f.natDegree ≤ 3) (hg : g.natDegree ≤ 5)
    (h₀ : f.coeff 0 = 1) (g₀ : g.coeff 0 = 1)
    (hL : L ≠ 0) (ht : theta 3 2 f g = C L*X^8) :
    ∃ a : K, a ≠ 0 ∧ f.coeff 1 = 12*a ∧ f.coeff 2 = 60*a^2 ∧
      f.coeff 3 = 96*a^3 ∧ g.coeff 1 = 18*a ∧ g.coeff 2 = 144*a^2 ∧
      g.coeff 3 = 576*a^3 ∧ g.coeff 4 = 1080*a^4 ∧ g.coeff 5 = 432*a^5 := by
  let a := f.coeff 1/12
  let t := (f.coeff 2-36*a^2)/2
  let r := f.coeff 3-12*a*t
  have f₁ : f.coeff 1 = 12*a := by dsimp [a]; ring
  have f₂ : f.coeff 2 = 2*t+36*a^2 := by dsimp [t]; ring
  have f₃ : f.coeff 3 = r+12*a*t := (sub_add_cancel ..).symm
  have fz (i : ℕ) (hi : 3 < i) : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi)
  have gz (i : ℕ) (hi : 5 < i) : g.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)
  have H (i : ℕ) := (theta_recurrence 3 2 g (show f.eval 0 = 1 by
    rw [← coeff_zero_eq_eval_zero,h₀]) i).symm.trans (congrArg (fun p => coeff p i) ht)
  have h1 := H 1
  have h2 := H 2
  have h3 := H 3
  have h4 := H 4
  have h5 := H 5
  have h6 := H 6
  have h7 := H 7
  have h8 := H 8
  norm_num [Finset.sum_range_succ,coeff_C_mul_X_pow,f₁,f₂,f₃,g₀,fz,gz] at h1 h2 h3 h4 h5 h6 h7 h8
  have g₁ : g.coeff 1 = 18*a := by linear_combination -h1/2
  rw [g₁] at h2 h3 h4
  have g₂ : g.coeff 2 = 108*a^2+3*t := by linear_combination -h2/4
  rw [g₂] at h3 h4 h5
  have g₃ : g.coeff 3 = 216*a^3+36*a*t+3*r/2 := by linear_combination -h3/6
  rw [g₃] at h4 h6
  have g₄ : g.coeff 4 = 108*a^2*t+9*a*r+3*t^2/2 := by linear_combination -h4/8
  rw [g₄] at h5 h6 h7
  have g₅ : g.coeff 5 = 9*a*t^2+3*t*r/2 := by linear_combination -h5/10
  rw [g₅] at h6 h7 h8
  have hr : 3*r^2 = 4*t^3 := by linear_combination 2*h6/3
  have hn : r ≠ 0 := by
    intro hz
    rw [hz] at hr
    have ht : t = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 3)
      linear_combination -hr/4
    simp [hz,ht,hL.symm] at h8
  have he : 3*a*r = -t^2 := by
    apply mul_left_cancel₀ hn
    linear_combination -2*h7/21 + 9*a*hr/7
  have hq : t = 12*a^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination -4*(3*a*r-t^2)*he/3 + t*hr/3
  have ha : a ≠ 0 := by
    intro hz
    simp [hz,hq,hn] at hr
  have hb : r = -48*a^3 := by
    rw [hq] at he
    apply mul_left_cancel₀ ha
    linear_combination he/3
  refine ⟨a,ha,f₁,?_⟩
  rw [f₂,f₃,g₂,g₃,g₄,g₅,hq,hb]
  refine ⟨?_,?_,g₁,?_,?_,?_,?_⟩ <;> ring

end J2.GD.Quint23
