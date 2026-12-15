module

public import J2.OuterFour.Window

/-! # All first correction coefficients, including the second Taylor coefficient of the cube root -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K]
    {P Q R T U V W : Plane K} {J a b w z c d : K}
    {p q e g N A B F L : K[X]} {m n k i j : ℕ}

open GD

theorem coeff_relation (hn : J ≠ 0)
    (hc : 13*C J*e = C c*X*(13*GD.radial p-12*p)) (i : ℕ) :
    144*p.coeff 12*e.coeff (i+1) = (13*(i:K)-12)*e.coeff 13*p.coeff i := by
  have h (j : ℕ) : 13*J*e.coeff (j+1) = c*((13*(j:K)-12)*p.coeff j) := by
    have ht := congrArg (fun f : K[X] => f.coeff (j+1)) hc
    rw [mul_assoc,mul_assoc (C c),coeff_ofNat_mul,coeff_C_mul,coeff_C_mul,coeff_X_mul,
      coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,radial_coeff] at ht
    linear_combination ht
  have hu := h 12
  norm_num at hu
  apply mul_left_cancel₀ (mul_ne_zero (show (13:K) ≠ 0 by norm_num) hn)
  linear_combination 144*p.coeff 12*h i - (13*i-12)*p.coeff i*hu

theorem rows (h : Chart P Q 3 4 2 5 4) (t : Tie P Q 3 4 4 1 3)
    (hd : x K^2 ∣ Q^3-P^4) (hn : J ≠ 0)
    (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9)
    (he : 3*i+j = 12) :
    144*(border P).coeff 12*(coeffX P i).coeff (j+1) =
      (13*(j:K)-12)*(border P).coeff 13*(coeffX P i).coeff j := by
  obtain ⟨c,hc⟩ := first_angle h t hd hj
  have hm := coeff_relation (div_ne_zero
    (mul_ne_zero (by norm_num) hn) (by norm_num : (2:K) ≠ 0)) hc j
  rw [← coeffX_zero] at hm ⊢
  simp only [coeffX_coeff,angle] at hm ⊢
  rwa [t.first.focus_read t.bp (i := 0) (j := 12) (q := 0) (by decide),
    t.first.focus_read t.bp (i := 1) (j := 13) (q := 0) (by decide),
    t.first.focus_read t.bp (i := 1) (j := j+1) (q := i) (by omega),
    t.first.focus_read t.bp (i := 0) (j := j) (q := i) (by omega)] at hm

omit [CharZero K] in
theorem two (p q : K[X]) : (p*q).coeff 1 = p.coeff 0*q.coeff 1 + p.coeff 1*q.coeff 0 := by
  simp [coeff_mul,Finset.Nat.antidiagonal_succ]

theorem slope (h : Chart P Q 3 4 2 5 4) (t : Tie P Q 3 4 4 1 3)
    (hd : x K^2 ∣ Q^3-P^4) (hn : J ≠ 0) (hj : localJac 6 8 P Q = MvPolynomial.C J*x K^9)
    (hp : border P = (X^4*A)^3) (ha : A.coeff 0 ≠ 0)
    (he : coeffX P 1 = 3*(X^4*A)^2*(X*B)) :
    16*A.coeff 0*B.coeff 1 = 3*A.coeff 1*B.coeff 0 := by
  have ht := rows h t hd hn hj (i := 1) (j := 9) (by decide)
  rw [hp,he,show (X^4*A)^3 = X^12*(A*A*A) by ring,
    show 3*(X^4*A)^2*(X*B) = X^9*(3*(A*A*B)) by ring] at ht
  rw [coeff_X_pow_mul _ 12 0,coeff_X_pow_mul _ 12 1,coeff_X_pow_mul _ 9 1,
    coeff_X_pow_mul _ 9 0] at ht
  norm_num [coeff_ofNat_mul,two,coeff_zero_eq_eval_zero] at ht ⊢
  rw [coeff_zero_eq_eval_zero] at ha
  apply mul_left_cancel₀ (mul_ne_zero (show (27:K) ≠ 0 by norm_num) (pow_ne_zero 4 ha))
  linear_combination ht

end J2.OuterFour
