module

public import J2.FourFive.Rows

/-! # Expansion of the Jacobian, before cancelling row factors -/

@[expose] public section
noncomputable section
namespace J2.FourFive
open Light MvPolynomial

variable {K : Type*} [Field K] {F : Form K} {G : Polynomial K} {j : K}

theorem dx (u : Polynomial K) : pderiv 0 (sqY u) = along (Polynomial.derivative u) := by
  simp [sqY,along_dx,y]

theorem dy (u : Polynomial K) : pderiv 1 (sqY u) = 2*y K := by
  simp [sqY,along_dy,y]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem calculate (F : Form K) (G : Polynomial K) (j : K) :
    localJac 24 30 F.first F.second - C j*(x K^49*moveY G^3) = expansion F G j := by
  have hr : y K^2+along F.u - sqY F.u = 0 := sub_self _
  simp only [Form.first,Form.second,left,right,localJac,radial,moveY,
    map_add,pderiv_mul,pderiv_pow,along_dx,along_dy,dx,dy,pderiv_C,
    show pderiv 0 (x K) = 1 from pderiv_X_self _,show pderiv 1 (y K) = 1 from pderiv_X_self _,
    show pderiv 0 (y K) = 0 from pderiv_X_of_ne (by decide),
    show pderiv 1 (x K) = 0 from pderiv_X_of_ne (by decide),
    expansion,rowTerm,map_sub,map_pow,map_mul,map_ofNat,along_X,along_C,
    map_zero,zero_mul,mul_zero,zero_add,add_zero,mul_one]
  push_cast
  linear_combination (8*x K^31*along (Polynomial.derivative F.m)*sqY F.u^3+
      4*x K^43*along (Polynomial.derivative F.m)*sqY F.u*along F.p+
      2*x K^49*along (Polynomial.derivative F.m)*along F.q-
      2*x K^37*along (Polynomial.derivative F.p)*sqY F.u^2*C F.l-
      2*x K^43*along (Polynomial.derivative F.q)*sqY F.u*C F.l-
      2*x K^49*along (Polynomial.derivative F.r)*C F.l-
      x K^49*y K*C j+3*x K^49*along G*C j)*hr

theorem System.rows (h : System F G j) : Rows F G j :=
  read (by rw [← calculate,h.equation,sub_self])

end J2.FourFive
