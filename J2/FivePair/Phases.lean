module

public import J2.FivePair.Normalized

/-! # Two finite convolutions from the resonant three-halves power -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD Check

variable {K : Type*} [Field K] {a b c d e u v w t J L : K}
    {A B f g l s : K[X]}

variable [CharZero K]


set_option maxHeartbeats 2400000 in
theorem Normalized.phases (h : Normalized f a c d e t) (hs : Jet 3 2 11 f s) :
    s.coeff 8*(a*t)+9*s.coeff 9/2 = phaseOne a c d e*t^9 ∧
    2*s.coeff 8*((a^2+1/2)*t^2)+6*s.coeff 9*(2*a*t)+10*s.coeff 10 =
      phaseTwo a c d e*t^10 := by
  have hf := h.high
  have g₀ : s.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,hs.value]
  have g₁ : s.coeff 1 = (6*a)*t^1 := by
    have h₀ := hs.recurrence 1 (by decide)
    norm_num [Finset.sum_range_succ,h.one,
      g₀] at h₀
    linear_combination h₀/2
  have g₂ : s.coeff 2 = (15*a^2+3/2)*t^2 := by
    have h₀ := hs.recurrence 2 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,
      g₀,g₁] at h₀
    linear_combination h₀/4
  have g₃ : s.coeff 3 = (20*a^3+6*a+3*c/2)*t^3 := by
    have h₀ := hs.recurrence 3 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,h.three,
      g₀,g₁,g₂] at h₀
    linear_combination h₀/6
  have g₄ : s.coeff 4 = (15*a^4+9*a^2+9*a*c/2+3*d/2+3/8)*t^4 := by
    have h₀ := hs.recurrence 4 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,
      g₀,g₁,g₂,g₃] at h₀
    linear_combination h₀/8
  have g₅ : s.coeff 5 = (6*a^5+6*a^3+9*a^2*c/2+3*a*d+3*a/4+3*c/4+3*e/2)*t^5 := by
    have h₀ := hs.recurrence 5 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,h.five,
      g₀,g₁,g₂,g₃,g₄] at h₀
    linear_combination h₀/10
  have g₆ : s.coeff 6 = (a^6+3*a^4/2+3*a^3*c/2+3*a^2*d/2+3*a^2/8+3*a*c/4+3*a*e+3*c^2/8
      +3*d/4-1/16)*t^6 := by
    have h₀ := hs.recurrence 6 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,h.five,hf,
      g₀,g₁,g₂,g₃,g₄,g₅] at h₀
    linear_combination h₀/12
  have g₇ : s.coeff 7 = (3*a^2*e/2+3*c*d/4-3*c/16+3*e/4)*t^7 := by
    have h₀ := hs.recurrence 7 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,h.five,hf,
      g₀,g₁,g₂,g₃,g₄,g₅,g₆] at h₀
    linear_combination h₀/14
  have g₈ : s.coeff 8 = (-3*a*c*d/4+3*a*c/16-3*c^2/16+3*c*e/4+3*d^2/8-3*d/16+3/128)*t^8 := by
    have h₀ := hs.recurrence 8 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,h.five,hf,
      g₀,g₁,g₂,g₃,g₄,g₅,g₆,g₇] at h₀
    linear_combination h₀/16
  have g₉ : s.coeff 9 = (3*a^2*c*d/4-3*a^2*c/16+3*a*c^2/8-3*a*c*e/4-3*a*d^2/4+3*a*d/8
      -3*a/64-c^3/16-3*c*d/8+3*c/32+3*d*e/4-3*e/16)*t^9 := by
    have h₀ := hs.recurrence 9 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,h.five,hf,
      g₀,g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈] at h₀
    linear_combination h₀/18
  have g₁₀ : s.coeff 10 = (-3*a^3*c*d/4+3*a^3*c/16-9*a^2*c^2/16+3*a^2*c*e/4+9*a^2*d^2/8
      -9*a^2*d/16+9*a^2/128+3*a*c^3/16+9*a*c*d/8-9*a*c/32-3*a*d*e/2+3*a*e/8-3*c^2*d/16
      +9*c^2/64-3*c*e/8-3*d^2/16+3*d/32+3*e^2/8-3/256)*t^10 := by
    have h₀ := hs.recurrence 10 (by decide)
    norm_num [Finset.sum_range_succ,h.one,h.two,h.three,h.four,h.five,hf,
      g₀,g₁,g₂,g₃,g₄,g₅,g₆,g₇,g₈,g₉] at h₀
    linear_combination h₀/20
  rw [g₈,g₉,g₁₀]
  unfold phaseOne phaseTwo
  constructor <;> ring

end J2.FivePair
