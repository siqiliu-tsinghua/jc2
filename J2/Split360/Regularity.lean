module

public import J2.Split360.Integrate
public import J2.Split360.Board

/-! # Nonintegral or nonpositive residues at the three centres -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {e b : K} {A D : K[X]}

private theorem residueTest {j k l : ℕ}
    (hb : b ≠ 0) (he : e ≠ 0) (hd : e ≠ b) (hj : 0 < j) (hk : k < j) :
    RegularEquation ((j:K[X])*(X-C e)*pair b)
      ((k:K[X])*pair b-(l:K[X])*(X-C e)*derivative (pair b)) := by
  intro z hz n hn h
  simp only [pair,derivative_mul,derivative_natCast,derivative_X_sub_C,derivative_X,
    eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_natCast,eval_one,
    zero_mul,one_mul,zero_add] at hz h
  have ht : (n:K)*j+l ≠ 0 := by
    exact_mod_cast (show n*j+l ≠ 0 by have := Nat.mul_pos hn hj;omega)
  have hs : (n:K)*j-k ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show n*j ≠ k by have := Nat.le_mul_of_pos_left j hn; omega))
  have h₁ : (j:K) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rcases mul_eq_zero.mp hz with hx|hx
  · have hh := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left h₁)
    subst z
    apply mul_ne_zero hs (mul_ne_zero he (sub_ne_zero.mpr hd))
    linear_combination h
  rcases mul_eq_zero.mp hx with hx|hx
  · subst z
    apply mul_ne_zero ht (mul_ne_zero he hb)
    linear_combination h
  have hh := sub_eq_zero.mp hx
  subst z
  apply mul_ne_zero ht (mul_ne_zero (sub_ne_zero.mpr hd.symm) hb)
  linear_combination h

theorem regular₁ (hb : b ≠ 0) (he : e ≠ 0) (hd : e ≠ b) :
    RegularEquation (3*(X-C e)*pair b) (pair b-5*(X-C e)*derivative (pair b)) := by
  simpa using residueTest (j:=3) (k:=1) (l:=5) hb he hd (by decide) (by decide)

theorem regular₃ (hb : b ≠ 0) (he : e ≠ 0) (hd : e ≠ b) :
    RegularEquation ((X-C e)*pair b) (-(2*(X-C e)*derivative (pair b))) := by
  simpa using residueTest (j:=1) (k:=0) (l:=2) hb he hd (by decide) (by decide)

end J2.Split360
