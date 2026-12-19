module

public import J2.ThreeEightyFour.QuinticEquations

/-! # The cases of a missing linear term -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K]
variable {b c d e h k : K}

theorem Rows.no_second (s : Rows 0 1 b c d e h k) : False := by
  have h₁ := s.eq13
  have h₂ := s.eq16
  have h₃ := s.eq17
  have h₄ := s.eq19
  norm_num at h₁ h₂ h₃ h₄
  have hsq : (2*c+d)^2-b^4 = 0 := by linear_combination h₂/15
  have he : b*(b^4 + 10*b^2*(2*c+d) + 10*(2*c+d)^2) = 0 := by
    linear_combination -(h₃+h₄)/6 - (c+d)*h₁/4
  have hb : b = 0 := by
    have hf : ((2*c+d)-b^2)*((2*c+d)+b^2) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hf with h₅|h₅
    · apply eq_zero_of_pow_eq_zero (n := 5)
      linear_combination (he - b*(10*(2*c+d)+20*b^2)*h₅)/21
    · apply eq_zero_of_pow_eq_zero (n := 5)
      linear_combination he - 10*b*(2*c+d)*h₅
  subst b
  have hd : d = -2*c := by
    have h₅ : 2*c+d = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      simpa using hsq
    linear_combination h₅
  subst d
  have hx := s.eq15
  norm_num at h₁ h₃ hx
  exact (mul_ne_zero hx.1 hx.2) (by linear_combination -(h₃ + 3*c*h₁/2)/30)

theorem Rows.gaps (s : Rows 0 0 b c d e h k) : d = 0 ∧ h = 0 := by
  have hd := s.eq16
  norm_num at hd
  subst d
  have hh := s.eq22
  norm_num at hh
  exact ⟨rfl,hh⟩

end J2.ThreeEightyFour.Quintic
