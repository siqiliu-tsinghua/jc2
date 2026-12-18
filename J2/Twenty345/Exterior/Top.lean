module

public import J2.Twenty345.Exterior.Center

/-! # Leading two coefficients in each parity class of a quadratic power -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Reverse
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Residue
variable {K : Type*} [Field K] {P Q : Plane K} {o : Bud K}
    {i j k n m : ℕ} {d s : K} {A B : K[X]}

namespace Exterior

private theorem leading (h : B.natDegree ≤ 1) (d : K) (k j : ℕ) :
    ((X^2-C d)^k*B).coeff (2*k+j) = B.coeff j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu := natDegree_mul_le (p := (X^2-C d)^k) (q := B)
    rw [natDegree_pow,natDegree_X_pow_sub_C] at hu
    have hz : ((X^2-C d)^k*B).coeff (2*k+j+2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [pow_succ',mul_assoc,sub_mul,coeff_sub,coeff_C_mul,
      show 2*(k+1)+j = 2*k+j+2 by omega,coeff_X_pow_mul,hz,mul_zero,sub_zero,ih]

private theorem second (h : B.natDegree ≤ 1) (d : K) (k : ℕ) (hj : j < 2) :
    ((X^2-C d)^(k+1)*B).coeff (2*k+j) = -((k:K)+1)*d*B.coeff j := by
  induction k with
  | zero =>
    rw [pow_one,sub_mul,coeff_sub,coeff_C_mul,coeff_X_pow_mul',ite_eq_right (by omega)]
    simp
  | succ k ih =>
    rw [pow_succ' _ (k+1),mul_assoc,sub_mul,coeff_sub,coeff_C_mul,leading h,
      show 2*(k+1)+j = 2*k+j+2 by omega,coeff_X_pow_mul,ih,Nat.cast_succ]
    ring

theorem adjacent (hd : A.natDegree ≤ 2*(k+1)+1) (hv : (X^2-C d)^(k+1) ∣ A)
    (hj : j < 2) :
    A.coeff (2*k+j) = -((k:K)+1)*d*A.coeff (2*(k+1)+j) := by
  by_cases ha : A = 0
  · simp [ha]
  obtain ⟨B,rfl⟩ := hv
  rw [natDegree_mul (left_ne_zero_of_mul ha) (right_ne_zero_of_mul ha),
    natDegree_pow,natDegree_X_pow_sub_C] at hd
  have hb : B.natDegree ≤ 1 := by omega
  rw [second hb d k hj,leading hb]

end Exterior

end J2.Twenty345.Reverse
