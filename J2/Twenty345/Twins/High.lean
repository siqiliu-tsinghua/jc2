module

public import J2.Twenty345.Twins.Values

/-! # The missing fourth coefficient fixes both top coefficients of the sextic -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {F : Type*} [Field F] [CharP F 5] {H P : Polynomial F} {a b c d e f r : F} {p : ℕ → F}

theorem Values.high (h : Values a b c d e f r p) : a = 0 ∧ b = 2 ∧ e = c ∧ f = -1 := by
  have h₉ := h.r15
  have h₈ := h.r14
  have h₇ := h.r13
  have h₆ := h.r12
  have h₅ := h.r11
  have h₄ := h.gap
  have hₐ := h.r10
  have ha : a^5 = 0 := by grind only
  have ha' := eq_zero_of_pow_eq_zero ha
  subst a
  have h₃ := h.r9
  have h₂ := h.r8
  have h₁ := h.r7
  have hᵦ := h.r5
  have k₉ : p 9 = 1 := by grind only
  have k₈ : p 8 = 0 := by grind only
  have k₇ : p 7 = -2*b := by grind only
  have k₆ : p 6 = 2*c := by grind only
  have k₅ : p 5 = 2*b^2+d := by grind only
  rw [k₉,k₈,k₇,k₆,k₅] at h₃
  rw [k₈,k₇,k₆,k₅,h₄] at h₂
  rw [k₇,k₆,k₅,h₄] at h₁
  have k₃ : p 3 = -2*b^3+b*d-2*c^2-f := by grind only
  have k₂ : p 2 = -2*b^2*c+2*b*e+2*c*d := by grind only
  rw [k₃] at h₁
  have k₁ : p 1 = 2*b^4+2*b^2*d+2*b*c^2-2*b*f-2*c*e-d^2 := by grind only
  rw [k₁,k₂,k₃,h₄,k₅] at hᵦ
  have hb : (b-2)^5 = 0 := by
    clear * - hᵦ
    grind only
  have hb' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hb)
  have hp := h.plus
  have hm := h.minus
  exact ⟨rfl,hb',by grind only,by grind only⟩

end J2.Twenty345.Twins
