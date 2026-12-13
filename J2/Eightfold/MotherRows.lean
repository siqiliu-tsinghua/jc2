module

public import J2.Eightfold.AngleLaw

/-! # The last two clock rows for two eightfold roots and two simple roots

Send the heavy roots to ±1. Write the other factor as X² + sX + t.
After removing all four distinct roots the clock has degree eight.
-/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother
open Polynomial

variable {K : Type*} [Field K] {H Q R : Polynomial K} {s t d : K}

def quad (s t : K) : Polynomial K := X^2+C s*X+C t

def clockOp (H Q R : Polynomial K) : Polynomial K :=
  (13*derivative H*Q-H*derivative Q)*R-3*(H*Q)*derivative R

theorem expand_op (s t : K) (R : Polynomial K) :
    clockOp (X^2-1) (quad s t) R =
    C 24*(X^3*R)+C (25*s)*(X^2*R)+C (26*t+2)*(X^1*R)+C s*R -
    3*(X^4*derivative R+C s*(X^3*derivative R)+C (t-1)*(X^2*derivative R)-
      C s*(X^1*derivative R)-C t*derivative R) := by
  simp only [clockOp,quad,map_add,map_sub,derivative_pow,derivative_one,derivative_X,derivative_C,
    derivative_mul,map_mul,map_one,map_ofNat]
  norm_num [map_ofNat]
  ring

abbrev shifted (R : Polynomial K) (n k : ℕ) :=
  if k ≤ n then R.coeff (n-k) else 0

theorem row (he : clockOp (X^2-1) (quad s t) R = C d) (n : ℕ) (hn : n ≠ 0) :
    24*shifted R n 3 + 25*s*shifted R n 2 + (26*t+2)*shifted R n 1 + s*R.coeff n -
    3*(shifted (derivative R) n 4+s*shifted (derivative R) n 3+
      (t-1)*shifted (derivative R) n 2-s*shifted (derivative R) n 1-t*(derivative R).coeff n) = 0 := by
  rw [expand_op] at he
  simpa only [coeff_add,coeff_sub,coeff_ofNat_mul,coeff_C_mul,coeff_X_pow_mul',coeff_C,
    ite_eq_right hn,shifted] using congrArg (fun p => coeff p n) he

def first (k y : K) :=
  15309*k^2+36936*k*y^2-163296*k*y+153090*k+10450*y^4-90288*y^3+
    258552*y^2-272160*y+76545

def second (k y : K) :=
  -14742*k^2*y+42525*k^2-5928*k*y^3+58968*k*y^2-147420*k*y+85050*k+
    5434*y^4-41496*y^3+98280*y^2-73710*y+8505

variable [CharZero K]

/- The triangular coefficient comparison is performed before dividing by
the leading coefficient of the remaining clock. -/
set_option maxHeartbeats 1300000 in
theorem equations (hd : R.natDegree = 8) (he : clockOp (X^2-1) (quad s t) R = C d)
    {c w : K} (hc : c ≠ 0) (hw : w ≠ 0) (hs : s = c*w) (ht : t = w-1) :
    first (c^2) (c^2*w) = 0 ∧ second (c^2) (c^2*w) = 0 := by
  have hr (j : ℕ) (hj : 8 < j) : R.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hn : R.coeff 8 ≠ 0 := by
    rw [← hd,coeff_natDegree,leadingCoeff_ne_zero]
    intro hz
    simp [hz] at hd
  have h7 : R.coeff 7 = R.coeff 8*(-s/3) := by
    have ex := row he 10 (by decide)
    norm_num [shifted,coeff_derivative,hr] at ex
    linear_combination ex/3
  have h6 : R.coeff 6 = R.coeff 8*((2*s^2-3*t-39)/9) := by
    have ex := row he 9 (by decide)
    norm_num [shifted,coeff_derivative,hr,h7] at ex
    linear_combination ex/6
  have h5 : R.coeff 5 = R.coeff 8*(-s*(14*s^2-36*t-117)/81) := by
    have ex := row he 8 (by decide)
    norm_num [shifted,coeff_derivative,hr,h6,h7] at ex
    linear_combination ex/9
  have h4 : R.coeff 4 = R.coeff 8*((35*s^4-126*s^2*t-234*s^2+54*t^2+351*t+1755)/243) := by
    have ex := row he 7 (by decide)
    norm_num [shifted,coeff_derivative,h5,h6,h7] at ex
    linear_combination ex/12
  have h3 : R.coeff 3 = R.coeff 8*(-s*(91*s^4-420*s^2*t-546*s^2+378*t^2+1404*t+1755)/729) := by
    have ex := row he 6 (by decide)
    norm_num [shifted,coeff_derivative,h4,h5,h6,h7] at ex
    linear_combination ex/15
  have h2 : R.coeff 2 = R.coeff 8*((728*s^6-4095*s^4*t-4095*s^4+5670*s^2*t^2+
      14742*s^2*t+10530*s^2-1134*t^3-6318*t^2-15795*t-36855)/6561) := by
    have ex := row he 5 (by decide)
    norm_num [shifted,coeff_derivative,h3,h4,h5,h6] at ex
    linear_combination ex/18
  have h1 : R.coeff 1 = R.coeff 8*(-s*(1976*s^6-13104*s^4*t-10647*s^4+
      24570*s^2*t^2+49140*s^2*t+24570*s^2-11340*t^3-44226*t^2-63180*t-36855)/19683) := by
    have ex := row he 4 (by decide)
    norm_num [shifted,coeff_derivative,h2,h3,h4,h5] at ex
    linear_combination ex/21
  have h0 : R.coeff 0 = R.coeff 8*((5434*s^8-41496*s^6*t-28392*s^6+
      98280*s^4*t^2+159705*s^4*t+61425*s^4-73710*s^2*t^3-221130*s^2*t^2-221130*s^2*t-73710*s^2+
      8505*t^4+44226*t^3+94770*t^2+110565*t+110565)/59049) := by
    have ex := row he 3 (by decide)
    norm_num [shifted,coeff_derivative,h1,h2,h3,h4] at ex
    linear_combination ex/24
  constructor
  · have ex := row he 2 (by decide)
    norm_num [shifted,coeff_derivative,h0,h1,h2,h3] at ex
    rw [hs,ht] at ex
    unfold first
    apply mul_left_cancel₀ (mul_ne_zero hn (mul_ne_zero hc (pow_ne_zero 5 hw)))
    linear_combination 59049*ex/13
  · have ex := row he 1 (by decide)
    norm_num [shifted,coeff_derivative,h0,h1,h2] at ex
    rw [hs,ht] at ex
    unfold second
    apply mul_left_cancel₀ (mul_ne_zero hn (pow_ne_zero 5 hw))
    linear_combination 59049*ex/26

end J2.Eightfold.Mother
