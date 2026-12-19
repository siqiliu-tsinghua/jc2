module

public import J2.ThreeEightyFour.QuinticEquations

/-! # Exclusion when the sixth coefficient vanishes after rescaling -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K]
variable {a b d e h k : K}

theorem Rows.third_zero (s : Rows 1 a 0 0 d e h k) : False := by
  have hd := s.eq16
  norm_num at hd
  subst d
  have he := s.eq18
  norm_num at he
  subst e
  have hh := s.eq22
  norm_num at hh
  subst h
  have hk := s.eq13
  norm_num at hk
  subst k
  have hx := s.eq12
  norm_num at hx

set_option maxHeartbeats 600000 in
theorem Rows.sixth (s : Rows 1 a b 0 d e h k) : False := by
  by_cases hb : b = 0
  · subst b
    exact s.third_zero
  have h₁ := s.eq16
  have h₂ := s.eq17
  have h₃ := s.eq18
  norm_num at h₁ h₂ h₃
  have hs : a^2 + b = 0 := by
    apply (mul_eq_zero.mp (show b^10*(a^2+b) = 0 from ?_)).resolve_left (pow_ne_zero _ hb)
    linear_combination (75/2)*((d*(2*d+e)+a*b^5/5)*h₂/30 -
      (2*d+e)^2*h₁/15 - (a^2*b^4+2*b^5/5)*h₃/15)
  have hbs : b = -a^2 := by linear_combination hs
  subst b
  have ha : a ≠ 0 := by intro he; apply hb; rw [he]; norm_num
  have hs' : 5*d^2 - 3*a^10 = 0 := by linear_combination h₁/3
  have hd : d ≠ 0 := by
    intro he
    rw [he] at hs'
    norm_num [ha] at hs'
  have he : e = -2*d-a*d/3 := by
    apply mul_left_cancel₀ hd
    linear_combination h₂/30 + a*hs'/15
  have hh : h = 2*a*d-2*a*e+2*a^2*d+2*d+3*e := by
    apply mul_left_cancel₀ hd
    have h₄ := s.eq19
    norm_num at h₄
    linear_combination h₄/30
  have h₅ := s.eq20
  have h₀ := s.eq13
  rw [hh,he] at h₅ h₀
  norm_num at h₅ h₀
  have hx : 3*a^5+5*d = 0 := by
    apply (mul_eq_zero.mp (show (10*a^3*d)*(3*a^5+5*d) = 0 from ?_)).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hd)
    linear_combination h₅ + 3*d*h₀/2
  apply pow_ne_zero 10 ha
  linear_combination ((5*d-3*a^5)*hx-5*hs')/6

end J2.ThreeEightyFour.Quintic
