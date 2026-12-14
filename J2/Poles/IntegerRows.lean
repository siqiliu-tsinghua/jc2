module

public import J2.Poles.Angle

/-! # The constant and quadratic equations at a depressed quartic terminal angle -/

@[expose] public section
noncomputable section
namespace J2.Poles.Square
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {A B R : Polynomial K} {v L : K}

private theorem integer_scalar {l q p a b c d e f u t : K}
    (h₈ : -2*f = 0) (h₇ : -4*e+6*p = 0) (h₆ : -6*d+4*f*p+9*q = 0)
    (h₅ : -8*c+2*e*p+7*f*q+12*l = 0) (h₄ : -10*b+5*e*q+10*f*l = 0)
    (h₃ : -12*a-2*c*p+3*d*q+8*e*l = 0) (h₂ : -4*b*p+c*q+6*d*l = 0)
    (h₀ : -3*a*q+2*b*l = L)
    (r₆ : 1 = t) (r₅ : f = u) (r₃ : d-v = q*t+p*u) : 9*v^3 = -L := by
  have hf : f = 0 := by linear_combination -h₈/2
  subst f t u
  have he : e = 3*p/2 := by linear_combination -h₇/4
  have hd : d = 3*q/2 := by linear_combination -h₆/6
  subst e d
  have hc : c = 3*l/2+3*p^2/8 := by linear_combination -h₅/8
  have hb : b = 3*p*q/4 := by linear_combination -h₄/10
  have hv : v = q/2 := by linear_combination -r₃
  subst c b v
  linear_combination -h₀ + q*h₃/4 - p*h₂/14

set_option maxHeartbeats 1400000 in
theorem integer_rows (ha : A.natDegree = 4) (hb : B.natDegree = 6)
    (hA : A.coeff 4 = 1) (hB : B.coeff 6 = 1) (hp : A.coeff 3 = 0)
    (he : 2*A*derivative B-3*derivative A*B = C L)
    (hd : R.degree < 4) (hr : R.coeff 3 = v) (hv : A ∣ B-R) : 9*v^3 = -L := by
  obtain ⟨T,hT⟩ := hv
  have hl := quotient_bound ha (by decide) (n := 2) hb hd hT
  have hA' (i : ℕ) (hi : 4 < i) : A.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hB' (i : ℕ) (hi : 6 < i) : B.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hT' (i : ℕ) (hi : 2 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hR' := (degree_lt_iff_coeff_zero R 4).mp hd
  have e8 := congrArg (fun p : Polynomial K => p.coeff 8) he
  have e7 := congrArg (fun p : Polynomial K => p.coeff 7) he
  have e6 := congrArg (fun p : Polynomial K => p.coeff 6) he
  have e5 := congrArg (fun p : Polynomial K => p.coeff 5) he
  have e4 := congrArg (fun p : Polynomial K => p.coeff 4) he
  have e3 := congrArg (fun p : Polynomial K => p.coeff 3) he
  have e2 := congrArg (fun p : Polynomial K => p.coeff 2) he
  have e0 := congrArg (fun p : Polynomial K => p.coeff 0) he
  have r6 := congrArg (fun p : Polynomial K => p.coeff 6) hT
  have r5 := congrArg (fun p : Polynomial K => p.coeff 5) hT
  have r3 := congrArg (fun p : Polynomial K => p.coeff 3) hT
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e8 e7 e6 e5 e4 e3 e2 e0 r6 r5 r3
  norm_num at e8 e7 e6 e5 e4 e3 e2 e0 r6 r5 r3
  simp (disch := decide) only [hA',hB',hT',hR',hr,hA,hB,hp,mul_zero,zero_mul,mul_one,one_mul,
    add_zero,zero_add,sub_zero] at e8 e7 e6 e5 e4 e3 e2 e0 r6 r5 r3
  apply integer_scalar (l := A.coeff 0) (q := A.coeff 1) (p := A.coeff 2) (a := B.coeff 0)
    (b := B.coeff 1) (c := B.coeff 2) (d := B.coeff 3) (e := B.coeff 4)
    (f := B.coeff 5) (u := T.coeff 1) (t := T.coeff 2)
  · linear_combination e8
  · linear_combination e7
  · linear_combination e6
  · linear_combination e5
  · linear_combination e4
  · linear_combination e3
  · linear_combination e2
  · linear_combination e0
  · linear_combination r6
  · linear_combination r5
  · linear_combination r3

end J2.Poles.Square
