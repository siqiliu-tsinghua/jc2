module

public import J2.Small360.Parity

/-! # From a missing fifth coefficient to the two parity classes -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {A B R : K[X]} {u L : K} {b : ℕ}

set_option maxHeartbeats 2300000 in
theorem even_rows (ha : A.natDegree = 6) (hb : B.natDegree = 9)
    (hA : A.coeff 6 = 1) (hB : B.coeff 9 = 1) (hp : A.coeff 5 = 0) (hn : L ≠ 0)
    (he : 2*A*derivative B-3*derivative A*B = C L) :
    A.coeff 3 = 0 ∧ A.coeff 1 = 0 ∧ B.coeff 0 = 0 ∧ B.coeff 2 = 0 ∧
      B.coeff 4 = 0 ∧ B.coeff 6 = 0 ∧ B.coeff 8 = 0 := by
  have hA' (i : ℕ) (hi : 6 < i) : A.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hB' (i : ℕ) (hi : 9 < i) : B.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have e13 := congrArg (fun p : K[X] => p.coeff 13) he
  have e12 := congrArg (fun p : K[X] => p.coeff 12) he
  have e11 := congrArg (fun p : K[X] => p.coeff 11) he
  have e10 := congrArg (fun p : K[X] => p.coeff 10) he
  have e9 := congrArg (fun p : K[X] => p.coeff 9) he
  have e8 := congrArg (fun p : K[X] => p.coeff 8) he
  have e7 := congrArg (fun p : K[X] => p.coeff 7) he
  have e6 := congrArg (fun p : K[X] => p.coeff 6) he
  have e5 := congrArg (fun p : K[X] => p.coeff 5) he
  have e4 := congrArg (fun p : K[X] => p.coeff 4) he
  have e3 := congrArg (fun p : K[X] => p.coeff 3) he
  have e2 := congrArg (fun p : K[X] => p.coeff 2) he
  have e1 := congrArg (fun p : K[X] => p.coeff 1) he
  have e0 := congrArg (fun p : K[X] => p.coeff 0) he
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e13 e12 e11 e10 e9 e8 e7 e6 e5 e4 e3 e2 e1 e0
  norm_num at e13 e12 e11 e10 e9 e8 e7 e6 e5 e4 e3 e2 e1 e0
  simp (disch := decide) only [hA',hB',hA,hB,hp,mul_zero,zero_mul,mul_one,one_mul,
    add_zero,zero_add] at e13 e12 e11 e10 e9 e8 e7 e6 e5 e4 e3 e2 e1 e0
  apply parity_scalar (a := A.coeff 4) (b := A.coeff 3) (c := A.coeff 2) (d := A.coeff 1)
    (e := A.coeff 0) (f1 := B.coeff 1) (f3 := B.coeff 3) (f5 := B.coeff 5) (f7 := B.coeff 7) hn
  · linear_combination e13
  · linear_combination e12
  · linear_combination e11
  · linear_combination e10
  · linear_combination e9
  · linear_combination e8
  · linear_combination e7
  · linear_combination e6
  · linear_combination e5
  · linear_combination e4
  · linear_combination e3
  · linear_combination e2
  · linear_combination e1
  · linear_combination e0

end J2.Small360
