module

public import J2.ThreeEightyFour.QuinticSixth

/-! # Division by the nonzero sixth coefficient and elimination of the twelfth -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K]

structure Ratios (a b c X w E H : K) : Prop where
  ne : c ≠ 0
  ratio : b^2 = w*c
  eq16 :
    10*E + 5*X^2 - 20*X - 5*a^2*w^2 - 40*a - 2*b*w^2 + 20*b + 10 = 0
  eq17 :
    -5*E*X + 10*E*a - 15*E + 5*H + 10*X^2 + 30*X*a - 20*X*b + 5*X + 5*a^2 - a*b*w^2 -
    10*a*b + 30*a - 10 = 0
  eq18 :
    15*E^2 - 60*E*X - 90*E*a^2 - 30*E*a + 30*E - 30*H*a + 60*X^2 + 120*X*a*b +
    180*X*a - 60*X + 90*a^3 - 60*a^2*b*w + 30*a^2 - 60*a - b^2*w^2 - 30*b^2*w -
    90*b^2 - 20*c + 15 = 0
  eq19 :
    -2*E*X*a + 3*E*X - 2*E*a^2 + 3*E*a - H*X - H*a - 2*X^2*a + 2*X^2*b - 2*X^2 -
    3*X*a^2 + 4*X*a*b - 8*X*a + 2*X - a^3 + 2*a^2*b - 6*a^2 + 2*a = 0
  eq20 :
    2*E^2*a - 3*E^2 + E*H + 3*E*X*a^2 - 3*E*X*a + 5*E*X + 6*E*a^3 - 11*E*a^2 +
    17*E*a - 5*E + H*X*a - H*X + 2*H*a^2 - 3*H*a + H - 4*X^2*a*b - 2*X^2*b - 2*X^2 -
    3*X*a^3 + 2*X*a^2*b*w - 8*X*a^2*b + 4*X*a^2 - 4*X*a*b - 12*X*a + X*b^2*w +
    6*X*b^2 + 2*X*c + 4*X - 6*a^4 + 4*a^3*b*w + 11*a^3 - 2*a^2*b - 21*a^2 + a*b^2*w +
    6*a*b^2 + 2*a*c + 12*a - 2 = 0
  eq21 :
    -15*E^2*a^2 + 5*E^2*a - 10*E^2*b + 15*E^2 - 5*E*H*a - 5*E*H + 25*E*X*a^2 +
    20*E*X*a*b - 40*E*X*a + 40*E*X*b - 25*E*X + 55*E*a^3 - 10*E*a^2*b*w - 70*E*a^2 +
    80*E*a*b - 60*E*a - 5*E*b^2*w - 30*E*b^2 - 20*E*b - 10*E*c + 25*E + 10*H*X*a +
    5*H*X + 15*H*a^2 + 10*H*a - 5*H + 10*X^2*a^2 - 30*X^2*a*b + 30*X^2*a - 30*X^2*b +
    10*X^2 + 10*X*a^2*b*w - 60*X*a^2*b + 130*X*a^2 - 120*X*a*b + 20*X*a + 5*X*b^2*w +
    30*X*b^2 + 40*X*b + 10*X*c - 20*X - 25*a^4 + 20*a^3*b*w - 10*a^3*b + 130*a^3 -
    10*a^2*b*w - 150*a^2*b + 20*a^2 + 15*a*b^2*w + 90*a*b^2 + 80*a*b + 30*a*c -
    50*a - b^3*w - 10*b^3 - 5*b^2*w - 30*b^2 - 10*b*c - 10*b - 10*c + 10 = 0

variable {a b c d e h k X w E H : K}

set_option maxHeartbeats 4000000 in
theorem Rows.ratios (s : Rows 1 a b c d e h k) (hc : c ≠ 0)
    (hd : d = (1-X-2*a)*c) (he : e = E*c) (hh : h = H*c) (hw : b^2 = w*c) :
    Ratios a b c X w E H := by
  subst d e h
  have h₀ := s.eq13
  norm_num at h₀
  refine ⟨hc,hw,?_,?_,?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    have hj := s.eq16
    norm_num at hj
    linear_combination (1/3)*hj + (5*a^2*b^2 + 5*a^2*c*w + 2*b^3 + 2*b*c*w)*hw
  · apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    have hj := s.eq17
    norm_num at hj
    linear_combination (1/6)*hj + (a*b^3 + a*b*c*w)*hw
  · apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    have hj := s.eq18
    norm_num at hj
    linear_combination hj + (3*c/2)*h₀ + (60*a^2*b*c + b^4 + b^2*c*w + 30*b^2*c)*hw
  · apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    have hj := s.eq19
    norm_num at hj
    linear_combination (1/30)*hj + (-c/20)*h₀ + (0)*hw
  · apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    have hj := s.eq20
    norm_num at hj
    linear_combination (1/30)*hj + (-X*c/20 - a*c/10 + c/20)*h₀ + (-2*X*a^2*b*c -
      X*b^2*c - 4*a^3*b*c - a*b^2*c)*hw
  · apply mul_left_cancel₀ (pow_ne_zero 2 hc)
    have hj := s.eq21
    norm_num at hj
    linear_combination (1/6)*hj + (E*c/4)*h₀ + (10*E*a^2*b*c + 5*E*b^2*c - 10*X*a^2*b*c -
      5*X*b^2*c - 20*a^3*b*c + 10*a^2*b*c - 15*a*b^2*c + b^3*c +
      5*b^2*c)*hw

theorem Rows.reduce (s : Rows 1 a b c d e h k) : ∃ X w E H, Ratios a b c X w E H := by
  have hc : c ≠ 0 := by rintro rfl; exact s.sixth
  exact ⟨1-2*a-d/c,b^2/c,e/c,h/c,s.ratios hc
    (by field_simp; ring) (div_mul_cancel₀ _ hc).symm (div_mul_cancel₀ _ hc).symm
    (div_mul_cancel₀ _ hc).symm⟩

end J2.ThreeEightyFour.Quintic
