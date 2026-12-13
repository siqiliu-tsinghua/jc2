module

public import J2.Trace.Derivative

/-! # All finite trace moments of a constant or local Jacobian pair -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Trace.Base

variable {K : Type*} [Field K] (d : Base K) {Q : Plane K} {J : K}
  {i j n : ℕ} {E F : ℤ}

theorem res_nat (n : ℕ) (U : Plane K) :
    d.res (n*U) = (n:Polynomial K)*d.res U := by
  simpa using d.res_along (n:Polynomial K) U

theorem res_int (a : ℤ) (U : Plane K) :
    d.res (a*U) = (a:Polynomial K)*d.res U := by
  simpa using d.res_along (a:Polynomial K) U

theorem derivative_moment (Q : Plane K) (j : ℕ) :
    Polynomial.derivative (d.moment Q j) = -((j:Polynomial K)*d.res (Q^(j-1)*jac d.P Q)) := by
  rw [moment,d.derivative,jac_pow_right,mul_assoc,d.res_nat]

theorem constant_jac (hj : jac d.P Q = C J) (j : ℕ) :
    Polynomial.derivative (d.moment Q j) =
      -((j:Polynomial K)*Polynomial.C J*d.res (Q^(j-1))) := by
  rw [d.derivative_moment,hj,mul_comm _ (C J),← along_C,d.res_along,mul_assoc]

theorem local_trace (E F : ℤ) (U : Plane K) :
    eulerOp F 1 (d.tr U) = -d.res (localJac E F d.P U) := by
  have he : localJac E F d.P U =
      d.P*(E*pderiv 1 U)-F*(U*pderiv 1 d.P)-x K*jac d.P U := by
    rw [localJac,radial,radial,jac]; ring
  rw [he,d.res_sub,d.res_sub,d.res_zero (dvd_mul_right _ _),d.res_int,← along_X,d.res_along,
    eulerOp,d.derivative,Int.cast_one,one_mul]
  unfold tr
  ring

theorem local_moment (E F : ℤ) (Q : Plane K) (j : ℕ) :
    eulerOp (j*F) 1 (d.moment Q j) =
      -((j:Polynomial K)*d.res (Q^(j-1)*localJac E F d.P Q)) := by
  rw [moment,d.local_trace,localJac_pow,mul_assoc,d.res_nat]

theorem source (hj : localJac E F d.P Q = C J * x K^n) (j : ℕ) :
    eulerOp (j*F) 1 (d.moment Q j) =
      -((j:Polynomial K)*Polynomial.C J)*(Polynomial.X^n*d.res (Q^(j-1))) := by
  rw [d.local_moment E F Q j,hj,mul_comm _ (C J * _),
    show C J*x K^n = along (Polynomial.C J*Polynomial.X^n) by rw [map_mul,along_C,map_pow,along_X],
    d.res_along]
  ring

theorem missing [CharZero K] (hj : localJac E F d.P Q = C J * x K^n)
    (hi : i < n) (hne : (j:ℤ)*F ≠ i) :
    (d.moment Q j).coeff i = 0 := by
  apply euler_coeff_eq_zero (d.source hj j) _ (by simpa)
  rw [mul_left_comm,Polynomial.coeff_X_pow_mul',ite_eq_right (by omega)]

theorem resonance [CharZero K] (hj : localJac E F d.P Q = C J * x K^n)
    (hn : J ≠ 0) (hj' : 0 < j) (he : (j:ℤ)*F = (i:ℤ)+n) :
    (d.res (Q^(j-1))).coeff i = 0 := by
  have hh := congrArg (fun f : Polynomial K => f.coeff (i+n)) (d.source hj j)
  rw [coeff_eulerOp,one_mul,Nat.cast_add,he,sub_self,Int.cast_zero,zero_mul,
    ← Polynomial.C_eq_natCast,← map_mul,← map_neg,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left
    (neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hj'.ne') hn))

end J2.Trace.Base
