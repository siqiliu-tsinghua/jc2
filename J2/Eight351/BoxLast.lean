module

public import J2.Eight351.BoxCoeff

/-! # The low rows have no solution with nonzero constant term -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Box
open Eightfold.Mother

variable {K : Type*} [Field K] {R F M H S f : K[X]} {a b d c : K}
variable [CharZero K]

theorem eliminate (hb : b ≠ 0)
    (h₄ : 88*a^6-1100*a^3*b^2+150*a^3*d+792*b^4-315*b^2*d+324*d^2 = 0)
    (h₆ : 88*a^3-660*b^2+135*d = 0)
    (h₇ : 44*a^6-1980*a^3*b^2+135*a^3*d+2970*b^4-1215*b^2*d+1458*d^2 = 0) : False := by
  have hd : d = (660*b^2-88*a^3)/135 := by linear_combination h₆/135
  rw [hd] at h₄ h₇
  have h : a^3+2*b^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hb)
    linear_combination h₇/198-h₄/44
  apply pow_ne_zero 4 hb
  linear_combination (25*h₇/66-(218*a^3-4156*b^2)*h)/20387

set_option maxHeartbeats 1100000 in
theorem no_op (hd : R.natDegree = 11) (hc : c ≠ 0) (he : op a b d R = C c) : False := by
  obtain ⟨h10,h9,h8,h7,h6,h5⟩ := upper hd he
  obtain ⟨h4,h3,h2,h1,h0⟩ := lower hd he
  have hr : R.coeff 11 ≠ 0 := by
    rw [← hd,coeff_natDegree,leadingCoeff_ne_zero]
    intro hz
    simp [hz] at hd
  have ex := row he 0
  norm_num [shifted,coeff_derivative,h0,h1] at ex
  have ha : a ≠ 0 := by intro ha; exact hc (by simpa [ha] using ex.symm)
  have hb : b ≠ 0 := by intro hb; exact hc (by simpa [hb] using ex.symm)
  apply eliminate (a := a) (d := d) hb
  · have e := row he 4
    norm_num [shifted,coeff_derivative,h5,h4,h3,h2,h1,h0] at e
    apply mul_left_cancel₀ (mul_ne_zero hr hb)
    linear_combination -243*e/10
  · have e := row he 6
    norm_num [shifted,coeff_derivative,h7,h6,h5,h4,h3,h2,h1,h0] at e
    apply mul_left_cancel₀ (mul_ne_zero hr (mul_ne_zero (pow_ne_zero 2 ha) hb))
    linear_combination -729*e/13
  have e := row he 7
  norm_num [shifted,coeff_derivative,h8,h7,h6,h5,h4,h3,h2,h1] at e
  apply mul_left_cancel₀ hr
  linear_combination -729*e/4

end Box

end J2.Eight351
