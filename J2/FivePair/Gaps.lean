module

public import J2.FivePair.Normalized

/-! # The four angular gaps and the exact source normalization -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD Check

variable {K : Type*} [Field K] {a b c d e u v w t J L : K}
    {A B f g l s : K[X]}

variable [CharZero K]

set_option maxHeartbeats 1600000 in
theorem Normalized.equations (h : Normalized f a c d e t) (g₀ : TwoEighty.Five A B f g u L) :
    Equations a c d e ∧ 128*L = 20*u^9*t^11*determinant a c d e := by
  have hv := g₀.jet
  have hf := h.high
  have hg (j : ℕ) (hj : 6 < j) : g.coeff j = 0 :=
    coeff_eq_zero_of_natDegree_lt (by have := g₀.large.low; omega)
  have g₀' := g₀.large.base
  have g₁ : g.coeff 1 = (5*a)*t^1 := by
    have h₀ := hv.recurrence 1 (by decide)
    norm_num [Finset.sum_range_succ,h.one,
      g₀'] at h₀
    linear_combination h₀/4
  have g₂ : g.coeff 2 = (10*a^2+5/4)*t^2 := by
    have h₀ := hv.recurrence 2 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,
      g₀',g₁] at h₀
    linear_combination h₀/8
  have g₃ : g.coeff 3 = (10*a^3+15*a/4+5*c/4)*t^3 := by
    have h₀ := hv.recurrence 3 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,h.three,
      g₀',g₁,g₂] at h₀
    linear_combination h₀/12
  have g₄ : g.coeff 4 = (5*a^4+15*a^2/4+5*a*c/2+5/32+5*d/4)*t^4 := by
    have h₀ := hv.recurrence 4 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,
      g₀',g₁,g₂,g₃] at h₀
    linear_combination h₀/16
  have g₅ : g.coeff 5 = (a^5+5*a^3/4+5*a^2*c/4+5*a/32+5*a*d/4+5*c/16+5*e/4)*t^5 := by
    have h₀ := hv.recurrence 5 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,h.five,
      g₀',g₁,g₂,g₃,g₄] at h₀
    linear_combination h₀/20
  have g₆ : g.coeff 6 = (5*a*e/4-5/128+5*d/16+5*c^2/32)*t^6 := by
    have h₀ := hv.recurrence 6 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,h.five,hf,
      g₀',g₁,g₂,g₃,g₄,g₅] at h₀
    linear_combination h₀/24
  constructor
  · constructor
    · have h₀ := hv.recurrence 7 (by decide)
      norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,h.five,hf,hg,
        g₁,g₂,g₃,g₄,g₅,g₆] at h₀
      apply mul_left_cancel₀ (pow_ne_zero 7 h.tn)
      linear_combination -32*h₀/35
    · have h₀ := hv.recurrence 8 (by decide)
      norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,h.five,hf,hg,
        g₁,g₂,g₃,g₄,g₅,g₆] at h₀
      apply mul_left_cancel₀ (pow_ne_zero 8 h.tn)
      linear_combination -64*h₀/5
    · have h₀ := hv.recurrence 9 (by decide)
      norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,h.five,hf,hg,
        g₁,g₂,g₃,g₄,g₅,g₆] at h₀
      apply mul_left_cancel₀ (pow_ne_zero 9 h.tn)
      linear_combination -128*h₀/45
    · have h₀ := hv.recurrence 10 (by decide)
      norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,h.five,hf,hg,
        g₁,g₂,g₃,g₄,g₅,g₆] at h₀
      apply mul_left_cancel₀ (pow_ne_zero 10 h.tn)
      linear_combination -32*h₀/5
  have hn := g₀.unit
  have he := g₀.small.bracket g₀.large (pow_ne_zero _ hn) (pow_ne_zero _ hn)
    (by decide) g₀.da.le g₀.db.le (by decide : 5*(4*5) = 4*(5*5))
    (s := 11) (by decide) g₀.eqn
  have hx := congrArg (fun p : K[X] => p.coeff 11) he
  change (theta _ _ _ _).coeff 11 = _ at hx
  rw [theta_recurrence _ _ _ hv.base] at hx
  norm_num [Finset.sum_range_succ,h.five,hf,hg,g₆] at hx
  unfold determinant
  field_simp at hx
  linear_combination -hx/512

end J2.FivePair
