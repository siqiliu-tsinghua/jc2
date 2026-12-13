module

public import J2.Quartic.Canonical
public import J2.HundredEight.FourTerminal

/-! # An integral linear functional on coefficients 10 through 17 -/

@[expose] public section
noncomputable section
namespace J2.Quartic
open Polynomial

variable {K : Type*} [Field K] {A B T W V : Polynomial K}

def test (p : K) (f : Polynomial K) :=
  f.coeff 10 + p*f.coeff 11 - 78*p^2*f.coeff 12 + 122*p^3*f.coeff 13 +
    3561*p^4*f.coeff 14 - 10143*p^5*f.coeff 15 - 61432*p^6*f.coeff 16 +
    163816*p^7*f.coeff 17

theorem test_add (p : K) (f g : Polynomial K) :
    test p (f+g) = test p f + test p g := by
  simp only [test,coeff_add]
  ring

theorem test_zero (p : K) (hl : A.natDegree ≤ 8) : test p A = 0 := by
  simp (disch := omega) [test,coeff_eq_zero_of_natDegree_lt]

theorem quad_coeff (ht : T.natDegree ≤ 2) (f : Polynomial K) (n : ℕ) (hn : 2 ≤ n) :
    (T*f).coeff n =
      T.coeff 2 * f.coeff (n-2) + T.coeff 1 * f.coeff (n-1) + T.coeff 0 * f.coeff n := by
  conv_lhs => arg 1; arg 1; rw [T.as_sum_range_C_mul_X_pow' (show T.natDegree < 3 by omega)]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
  norm_num [Finset.sum_range_succ,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',
    coeff_X_mul]
  ring

theorem canonical_coeff (p : K) (n : ℕ) :
    (canonical p).coeff n =
      (if n = 8 then 1 else 0)+(if n = 6 then 84*p^2 else 0)+
      (if n = 5 then -176*p^3 else 0)+(if n = 4 then 2366*p^4 else 0)+
      (if n = 3 then -13536*p^5 else 0)+(if n = 2 then 26884*p^6 else 0)+
      (if n = 1 then -218864*p^7 else 0)+(if n = 0 then 268777*p^8 else 0) := by
  simp only [canonical,coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]

set_option maxHeartbeats 2000000 in
theorem test_square (p : K) (hv : V.natDegree ≤ 1) :
    test p (V*canonical p^2) = 0 := by
  have hh : V.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp (disch := decide) only [test,quad_coeff (show V.natDegree ≤ 2 by omega),hh,zero_mul,zero_add]
  norm_num [sq (canonical p),coeff_product,Finset.sum_range_succ,canonical_coeff]
  ring

set_option maxHeartbeats 2600000 in
theorem test_middle (p : K) (hw : W.natDegree ≤ 2) :
    test p (W*(canonical p*derivative (canonical p))) = 622592*p^7*W.coeff 2 := by
  simp (disch := decide) only [test,quad_coeff hw]
  norm_num [coeff_product,Finset.sum_range_succ,coeff_derivative,canonical_coeff]
  ring

set_option maxHeartbeats 4800000 in
theorem test_double (p : K) (ht : T.natDegree ≤ 2) :
    test p (T*(2*canonical p*derivative (derivative (canonical p))-
      derivative (canonical p)^2)) = 0 := by
  simp (disch := decide) only [test,quad_coeff ht]
  rw [sq (derivative (canonical p)),mul_assoc (2:Polynomial K)]
  norm_num [coeff_sub,coeff_ofNat_mul,coeff_product,Finset.sum_range_succ,coeff_derivative,canonical_coeff]
  ring

end J2.Quartic
