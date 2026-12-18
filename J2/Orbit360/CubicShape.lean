module

public import J2.Orbit360.IntegralAngle

/-! # Solving the signed cubic and quartic in characteristic nineteen -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial

variable {K : Type*} [Field K] {F G : K[X]} {a b c d e f g z : K}

structure Coefficients (a b c d e f g : K) : Prop where
  top : -3*a+2*d = 0
  next : -a*d-6*b+4*e = 0
  third : a*e-4*b*d-9*c+6*f = 0
  fourth : 3*a*f-2*b*e-7*c*d+8*g = 0
  fifth : 5*a*g-5*c*e = 0
  sixth : 2*b*g-3*c*f = 0

variable [CharP K 19]

theorem Coefficients.solve (h : Coefficients a b c d e f g) (hc : c ≠ 0) :
    ∃ s, s ≠ 0 ∧ a = 2*s ∧ b = 12*s^2 ∧ c = 15*s^3 := by
  have h₂ : (2:K) ≠ 0 := nz19 2 (by decide)
  obtain ⟨s,rfl⟩ : ∃ s : K, a = 2*s := ⟨a/2,(mul_div_cancel₀ _ h₂).symm⟩
  obtain ⟨w,rfl⟩ : ∃ w : K, b = s^2+2*w := ⟨(b-s^2)/2,by rw [mul_div_cancel₀ _ h₂]; ring⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have hd : d = 3*s := by
    apply mul_left_cancel₀ (nz19 2 (K := K) (by decide))
    linear_combination h₁
  subst d
  have he : e = 3*w+3*s^2 := by
    apply mul_left_cancel₀ (nz19 4 (K := K) (by decide))
    linear_combination h₂
  subst e
  have hf : 2*f = 3*c+6*w*s+2*s^3 := by
    apply mul_left_cancel₀ (nz19 3 (K := K) (by decide))
    linear_combination h₃
  have hg : 2*g = 3*c*s+3*w^2 := by
    apply mul_left_cancel₀ (nz19 8 (K := K) (by decide))
    linear_combination 2*h₄-6*s*hf
  have h₇ : w*(c-w*s) = 0 := by
    apply mul_left_cancel₀ (nz19 30 (K := K) (by decide))
    linear_combination 10*s*hg-2*h₅
  have h₈ : 9*c^2 = 12*w^3 := by
    linear_combination -2*h₆+2*(s^2+2*w)*hg-3*c*hf-6*s*h₇
  have hw : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 3 ≠ 0),mul_zero] at h₈
    exact mul_ne_zero (nz19 9 (by decide)) (pow_ne_zero _ hc) h₈
  have h₉ := sub_eq_zero.mp ((mul_eq_zero.mp h₇).resolve_left hw)
  rw [h₉] at h₈
  have h₀ : 4*w = 3*s^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (nz19 3 (by decide)) (pow_ne_zero 2 hw))
    linear_combination -h₈
  have h19 : (19:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 19
  refine ⟨s,fun he => hc (by rw [h₉,he,mul_zero]),rfl,?_,?_⟩
  · apply mul_left_cancel₀ (nz19 2 (K := K) (by decide))
    linear_combination h₀-s^2*h19
  apply mul_left_cancel₀ (nz19 4 (K := K) (by decide))
  linear_combination 4*h₉+s*h₀-3*s^3*h19

end J2.Orbit360
