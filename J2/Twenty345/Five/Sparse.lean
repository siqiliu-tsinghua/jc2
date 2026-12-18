module

public import J2.Twenty345.Five.Leading

/-! # The only possible shapes of the last seven or eight sites -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Five
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {F : Type*} [Field F] [CharP F 5] {G U V E : Polynomial F} {z w r : F} {j : ℕ}

theorem Long.sparse (h : Long G j 0 1) :
    (j = 1 ∧ ∃ a b : F, G = X^7+(C a*X+C b)*(X-1)) ∨
    (j = 2 ∧ ∃ a b c : F, G = X^8-X^7+C c*X^5+(C a*X+C b)*(X-1)^2) := by
  obtain ⟨E,he,hq⟩ := h.low
  rw [map_zero,sub_zero,map_one] at hq
  let a := E.coeff 1
  let b := E.coeff 0
  have hE : E = C a*X+C b := by
    conv_lhs => rw [E.as_sum_range_C_mul_X_pow' (show E.natDegree < 2 by omega)]
    simp [a,b,Finset.sum_range_succ,add_comm]
  rw [hE] at hq
  have hh := X_pow_dvd_iff.mp hq
  have h₀ := hh 0 (by decide)
  have h₁ := hh 1 (by decide)
  have h₂ := hh 2 (by decide)
  have h₃ := hh 3 (by decide)
  have h₄ := hh 4 (by decide)
  have hm := h.monic.coeff_natDegree
  have hf := G.as_sum_range_C_mul_X_pow
  rw [h.degree] at hm hf
  obtain ⟨ha,hb⟩ := h.leading
  have hj := h.bound
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · norm_num [coeff_sub,coeff_add,coeff_C_mul,coeff_X,coeff_C] at h₄ hb
    grind only
  · norm_num [coeff_sub,coeff_add,coeff_C_mul,coeff_X,coeff_C,mul_sub,add_mul,
      ← mul_assoc,coeff_mul_X] at h₀ h₁ h₂ h₃ h₄ ha hb hm
    have h₅ : G.coeff 5 = 0 := by grind only
    left
    refine ⟨rfl,a,b,?_⟩
    rw [← eq_neg_iff_add_eq_zero] at h₀
    norm_num [sub_eq_zero] at h₁ h₂
    conv_lhs => rw [hf]
    norm_num [Finset.sum_range_succ,hm,ha,h₀,h₁,h₂,h₃,h₄,h₅,map_sub]
    ring
  right
  refine ⟨rfl,a,b,G.coeff 5,?_⟩
  rw [show (C a*X+C b)*(X-1)^2 =
    C a*X^3+C (b-2*a)*X^2+C (a-2*b)*X+C b by rw [map_sub,map_sub,map_mul,map_mul,map_ofNat];ring] at hq
  have h₀ := X_pow_dvd_iff.mp hq 0 (by decide)
  have h₁ := X_pow_dvd_iff.mp hq 1 (by decide)
  have h₂ := X_pow_dvd_iff.mp hq 2 (by decide)
  have h₃ := X_pow_dvd_iff.mp hq 3 (by decide)
  have h₄ := X_pow_dvd_iff.mp hq 4 (by decide)
  simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h₀ h₁ h₂ h₃ h₄
  norm_num [sub_eq_zero] at h₀ h₁ h₂ h₃ h₄ ha hb hm
  have h₆ : G.coeff 6 = 0 := by grind only
  conv_lhs => rw [hf]
  norm_num [Finset.sum_range_succ,hm,ha,h₀,h₁,h₂,h₃,h₄,h₆,map_sub,map_mul,map_ofNat]
  ring

end J2.Twenty345.Five
