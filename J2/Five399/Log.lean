module

public import J2.Five399.Orbit

/-! # A logarithmic derivative on the two pairs of orbits -/

@[expose] public section
noncomputable section
namespace J2.Five399
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}

variable [CharZero K]

omit [CharZero K] in
theorem reverse_linear (z : K) : (X-C z).reverse = 1-C z*X := by
  ext i
  rw [coeff_reverse,natDegree_X_sub_C]
  by_cases hi : i ≤ 1
  · rw [revAt_le hi]
    interval_cases i <;> norm_num [coeff_sub,coeff_C_mul,coeff_C,coeff_X,Polynomial.coeff_one]
  rw [revAt_eq_self_of_lt (by omega),coeff_sub,coeff_X,coeff_C,coeff_sub,Polynomial.coeff_one,
    coeff_C_mul,coeff_X]
  split_ifs <;> first | omega | ring

def quad (u v : K) := 1-C u*X+C v*X^2

omit [CharZero K] in
theorem reverse_pair (a b : K) : (pair a b).reverse = quad (a+b) (a*b) := by
  rw [pair,reverse_mul_of_domain,reverse_linear,reverse_linear,quad,map_add,map_mul]
  ring

def logRow (F H T : K[X]) (s : K) :=
  8*derivative F*H*T-C s*F*derivative H*T-7*F*H*derivative T

omit [CharZero K] in
theorem cut (hu : F.eval 0 = 1) (hv : L.eval 0 = 1)
    (ht : X^5 ∣ (F^5*L)*(X*W)) : X^4 ∣ W := by
  rw [xpow_cancel (show (F^5*L).eval 0 ≠ 0 by simp [hu,hv]),show 5 = 4+1 by rfl,pow_succ',
    mul_dvd_mul_iff_left (X_ne_zero (R := K))] at ht
  exact ht

theorem double (hu : F.eval 0 = 1) (hv : L.eval 0 = 1)
    (h : Jet 3 7 5 (F^5*L^2) (F*L*W)) : X^4 ∣ logRow F L W 1 := by
  refine cut (L := L^2) hu (by simp [hv]) ?_
  convert h.theta_eq using 1
  simp only [theta,GD.radial,logRow,derivative_mul,derivative_pow,map_natCast,map_one]
  norm_num
  ring

theorem separate (hu : F.eval 0 = 1) (hv : L.eval 0 = 1)
    (h : Jet 3 7 5 (F^5*L) (F*L*W)) : X^4 ∣ logRow F L W 4 := by
  refine cut hu hv ?_
  convert h.theta_eq using 1
  simp only [theta,GD.radial,logRow,derivative_mul,derivative_pow,map_natCast,map_ofNat]
  norm_num
  ring

omit [CharZero K] in
theorem short (h : W.eval 0 = 1) (hd : W.natDegree ≤ 2) :
    W = 1+C (W.coeff 1)*X+C (W.coeff 2)*X^2 := by
  have hh := W.as_sum_range_C_mul_X_pow' (by omega : W.natDegree < 3)
  simpa [Finset.sum_range_succ,coeff_zero_eq_eval_zero,h] using hh

end J2.Five399
