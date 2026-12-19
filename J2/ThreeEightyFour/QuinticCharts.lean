module

public import J2.ThreeEightyFour.QuinticBezout

/-! # Specialization of the two bivariate identities -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K]
variable {a b X w q : K}

theorem HomogeneousRows.third (s : HomogeneousRows a b X w) : b ≠ 0 := by
  rintro rfl
  have hw : w = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right s.ne
    simpa using s.ratio.symm
  subst w
  have hn := s.ne
  have he := s.eq4
  have hh := s.eq5
  unfold quartic at hn
  have hx : X ≠ 0 := by intro he; subst X; norm_num at hn
  have hl : X = -a := by
    apply eq_neg_of_add_eq_zero_left
    exact (mul_eq_zero.mp he).resolve_right (by simp [hx])
  rw [hl] at hh hx
  apply hx
  apply eq_zero_of_pow_eq_zero (n := 5)
  norm_num at hh
  linear_combination hh/10

set_option maxHeartbeats 1800000 in
theorem HomogeneousRows.first (s : HomogeneousRows a b (-a) w) : False := by
  have hb := s.third
  have h₀ := s.ratio
  unfold quartic at h₀
  have h₁ := s.eq5
  have h₂ := s.eq6
  apply first_chart (a^2/b) w
  · field_simp
    linear_combination -h₀
  · field_simp
    linear_combination a*h₁/2
  · field_simp
    linear_combination h₂

set_option maxHeartbeats 6000000 in
theorem HomogeneousRows.second
    (s : HomogeneousRows (q*X/w) (5*(1-q^2)*X^2/(2*w*(q+w))) X w)
    (hw : w ≠ 0) (hx : X ≠ 0) (hl : q+w ≠ 0) (hn : q^2-1 ≠ 0) : False := by
  have h₀ := s.ratio
  unfold quartic at h₀
  have h₁ := s.eq5
  have h₂ := s.eq6
  apply second_chart q w
  · apply mul_left_cancel₀ (show 25*X^4*(q^2-1) ≠ 0 by simp [hx,hn])
    linear_combination (norm := (field_simp; ring1)) -(w^2*(q+w)^2)*h₀
  · apply mul_left_cancel₀ (show 5*X^5*(q^2-1) ≠ 0 by simp [hx,hn])
    linear_combination (norm := (field_simp; ring1)) (w^3*(q+w))*h₁
  · apply mul_left_cancel₀ (show 125*X^6*(q^2-1)^2 ≠ 0 by simp [hx,hn])
    linear_combination (norm := (field_simp; ring1)) (w^3*(q+w)^3)*h₂

end J2.ThreeEightyFour.Quintic
