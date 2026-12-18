module

public import J2.Eight351.BoxOp

/-! # Triangular solution of the high rows of the clock -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Box
open Eightfold.Mother

variable {K : Type*} [Field K] {R F M H S f : K[X]} {a b d c : K}
variable [CharZero K]

set_option maxHeartbeats 1200000 in
theorem upper (hd : R.natDegree = 11) (he : op a b d R = C c) :
    R.coeff 10 = 0 ∧
    R.coeff 9 = R.coeff 11*(11*a/3) ∧
    R.coeff 8 = R.coeff 11*(11*b/3) ∧
    R.coeff 7 = R.coeff 11*(44*a^2/9) ∧
    R.coeff 6 = R.coeff 11*(88*a*b/9) ∧
    R.coeff 5 = R.coeff 11*((220*a^3+396*b^2-27*d)/81) := by
  have hr (j : ℕ) (hj : 11 < j) : R.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h10 : R.coeff 10 = 0 := by
    have ex := row he 18
    norm_num [shifted,coeff_derivative,hr] at ex
    linear_combination ex/3
  have h9 : R.coeff 9 = R.coeff 11*(11*a/3) := by
    have ex := row he 17
    norm_num [shifted,coeff_derivative,hr] at ex
    linear_combination ex/6
  have h8 : R.coeff 8 = R.coeff 11*(11*b/3) := by
    have ex := row he 16
    norm_num [shifted,coeff_derivative,hr,h10] at ex
    linear_combination ex/9
  have h7 : R.coeff 7 = R.coeff 11*(44*a^2/9) := by
    have ex := row he 15
    norm_num [shifted,coeff_derivative,hr,h10,h9] at ex
    linear_combination ex/12
  have h6 : R.coeff 6 = R.coeff 11*(88*a*b/9) := by
    have ex := row he 14
    norm_num [shifted,coeff_derivative,hr,h10,h9,h8] at ex
    linear_combination ex/15
  have h5 : R.coeff 5 = R.coeff 11*((220*a^3+396*b^2-27*d)/81) := by
    have ex := row he 13
    norm_num [shifted,coeff_derivative,hr,h10,h9,h8,h7] at ex
    linear_combination ex/18
  exact ⟨h10,h9,h8,h7,h6,h5⟩

set_option maxHeartbeats 1200000 in
theorem lower (hd : R.natDegree = 11) (he : op a b d R = C c) :
    R.coeff 4 = R.coeff 11*(220*a^2*b/27) ∧
    R.coeff 3 = R.coeff 11*(5*a*(22*a^3+396*b^2-27*d)/243) ∧
    R.coeff 2 = R.coeff 11*(5*b*(88*a^3+132*b^2-27*d)/243) ∧
    R.coeff 1 = R.coeff 11*(a^2*(-22*a^3+1980*b^2-135*d)/729) ∧
    R.coeff 0 = R.coeff 11*(10*a*b*(-11*a^3+132*b^2-27*d)/729) := by
  have hr (j : ℕ) (hj : 11 < j) : R.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨h10,h9,h8,h7,h6,h5⟩ := upper hd he
  have h4 : R.coeff 4 = R.coeff 11*(220*a^2*b/27) := by
    have ex := row he 12
    norm_num [shifted,coeff_derivative,hr,h10,h9,h8,h7,h6] at ex
    linear_combination ex/21
  have h3 : R.coeff 3 = R.coeff 11*(5*a*(22*a^3+396*b^2-27*d)/243) := by
    have ex := row he 11
    norm_num [shifted,coeff_derivative,hr,h10,h9,h8,h7,h6,h5] at ex
    linear_combination ex/24
  have h2 : R.coeff 2 = R.coeff 11*(5*b*(88*a^3+132*b^2-27*d)/243) := by
    have ex := row he 10
    norm_num [shifted,coeff_derivative,h10,h9,h8,h7,h6,h5,h4] at ex
    linear_combination ex/27
  have h1 : R.coeff 1 = R.coeff 11*(a^2*(-22*a^3+1980*b^2-135*d)/729) := by
    have ex := row he 9
    norm_num [shifted,coeff_derivative,h10,h9,h8,h7,h6,h5,h4,h3] at ex
    linear_combination ex/30
  have h0 : R.coeff 0 = R.coeff 11*(10*a*b*(-11*a^3+132*b^2-27*d)/729) := by
    have ex := row he 8
    norm_num [shifted,coeff_derivative,h9,h8,h7,h6,h5,h4,h3,h2] at ex
    linear_combination ex/33
  exact ⟨h4,h3,h2,h1,h0⟩

end Box

end J2.Eight351
