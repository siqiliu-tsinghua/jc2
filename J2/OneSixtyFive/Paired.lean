module

public import J2.OneSixtyFive.Collect
public import J2.Check.Arithmetic

/-! # The two alternatives for a pair of triple roots -/

@[expose] public section
noncomputable section
namespace J2.OneSixtyFive

variable {K : Type*} [Field K] {a b v w p q J l m x : K}

theorem paired_cubes (hab : a ≠ b) (hj : J ≠ 0) (hs : v + w = 0)
    (hv : v^7 * ((a-b)^3*p)^3 = J) (hw : w^7 * ((b-a)^3*q)^3 = J) :
    p^3 = q^3 := by
  have hn := left_ne_zero_of_mul (hv.trans_ne hj)
  have ht := mul_ne_zero hn (pow_ne_zero 9 (sub_ne_zero.mpr hab))
  rw [show w = -v by linear_combination hs] at hw
  apply mul_left_cancel₀ ht
  linear_combination hv - hw

theorem paired (hab : a ≠ b) (hz : a*b = 1) (hx : x = -a-b)
    (he : (l*a+m)^3 = (l*b+m)^3) :
    l = 0 ∨ (2*m-x*l)^2 - (m^2-m*l*x+l^2) = 0 := by
  apply mul_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
  rw [mul_zero,hx]
  linear_combination he + (a-b)*l^3*hz

end J2.OneSixtyFive
