module

public import J2.HundredEight.FourTerminal

/-!
# The sixth moment of the critical polynomials

The quotient of w⁶ B by A has descending coefficients 1,a,b,u,v
in steps of three. A zero residue prescribes a sixth coefficient 0
in the Laurent expansion. The first eleven rows of 2AB'−3A'B then
force the bottom coefficient of A to vanish.
-/

@[expose] public section
noncomputable section
namespace J2.Eightfold
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1500000 in
theorem scalar {a b u v c1 c2 c3 c4 c5 d1 d2 d3 d4 d5 d6 d7 d8 : K}
    (h1 : d1 = c1+a)
    (h2 : d2 = c2+c1*a+b)
    (h3 : d3 = c3+c2*a+c1*b+u)
    (h4 : d4 = c4+c3*a+c2*b+c1*u+v)
    (h5 : d5 = c5+c4*a+c3*b+c2*u+c1*v)
    (e1 : -6*d1+9*c1 = 0)
    (e2 : -12*d2+3*c1*d1+18*c2 = 0)
    (e3 : -18*d3-3*c1*d2+12*c2*d1+27*c3 = 0)
    (e4 : -24*d4-9*c1*d3+6*c2*d2+21*c3*d1+36*c4 = 0)
    (e5 : -30*d5-15*c1*d4+15*c3*d2+30*c4*d1+45*c5 = 0)
    (e6 : -36*d6-21*c1*d5-6*c2*d4+9*c3*d3+24*c4*d2+39*c5*d1 = 0)
    (e7 : -42*d7-27*c1*d6-12*c2*d5+3*c3*d4+18*c4*d3+33*c5*d2 = 0)
    (e8 : -48*d8-33*c1*d7-18*c2*d6-3*c3*d5+12*c4*d4+27*c5*d3 = 0)
    (e9 : -39*c1*d8-24*c2*d7-9*c3*d6+6*c4*d5+21*c5*d4 = 0)
    (e10 : -30*c2*d8-15*c3*d7+15*c5*d5 = 0)
    (e11 : -21*c3*d8-6*c4*d7+9*c5*d6 = 0) :
    c5 = 0 := by
  have hC1 : c1 = 2*a := by linear_combination (1/3)*e1+2*h1
  have hD1 : d1 = 3*a := by rw [h1,hC1]; ring
  rw [hC1,hD1] at e2
  rw [hC1] at h2
  have hC2 : c2 = a^2+2*b := by linear_combination (1/6)*e2+2*h2
  have hD2 : d2 = 3*a^2+3*b := by rw [h2,hC2]; ring
  rw [hC1,hC2,hD1,hD2] at e3
  rw [hC1,hC2] at h3
  have hC3 : c3 = 2*a*b+2*u := by linear_combination (1/9)*e3+2*h3
  have hD3 : d3 = a^3+6*a*b+3*u := by rw [h3,hC3]; ring
  rw [hC1,hC2,hC3,hD1,hD2,hD3] at e4
  rw [hC1,hC2,hC3] at h4
  have hC4 : c4 = b^2+2*a*u+2*v := by linear_combination (1/12)*e4+2*h4
  have hD4 : d4 = 3*a^2*b+6*a*u+3*b^2+3*v := by rw [h4,hC4]; ring
  rw [hC1,hC3,hC4,hD1,hD2,hD4] at e5
  rw [hC1,hC2,hC3,hC4] at h5
  have hC5 : c5 = 2*b*u+2*a*v := by linear_combination (1/15)*e5+2*h5
  have hD5 : d5 = 3*a^2*u+3*a*b^2+6*a*v+6*b*u := by rw [h5,hC5]; ring
  simp only [hC1,hC2,hC3,hC4,hC5,hD1,hD2,hD3,hD4,hD5] at e6 e7 e8 e9 e10 e11
  have hD6 : d6 = 6*a*b*u+3*a^2*v+b^3+3*b*v+3*u^2/2 := by
    linear_combination -1/36*e6
  rw [hD6] at e7 e8 e9 e11
  have hD7 : d7 = 3*a*u^2/2+3*b^2*u+3*a*b*v+3*u*v := by
    linear_combination -1/42*e7
  rw [hD7] at e8 e9 e10 e11
  have hD8 : d8 = 3*b*u^2/2+3*a*v*u+3*v^2/2 := by
    linear_combination -1/48*e8
  rw [hD8] at e9 e10 e11
  have h9 : u^3-3*a*v^2 = 0 := by linear_combination -1/27*e9
  have h10 : b*v^2+u^2*v = 0 := by linear_combination -1/90*e10 - a/2*h9
  have h11 : u*v^2 = 0 := by
    linear_combination -1/99*e11 - (2*a^2+4*b)/11*h9 - 17*a/11*h10
  have hu : u = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 4)
    linear_combination u*h9+3*a*h11
  have hv : a*v = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [hu] at h9
    linear_combination -a/3*h9
  rw [hC5,hu,mul_zero,mul_assoc 2 a,hv,mul_zero,add_zero]

end J2.Eightfold
