module

public import J2.TripleSpectrum.Scale
public import J2.Local.Corrections

/-! # A normalized cube root and the spectral bracket modulo the tenth power -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}

variable [CharZero K]

/-- A finite cubic root in the parameter, with polynomial coefficients. -/
theorem root (hp : border P = 1) (n : ℕ) :
    ∃ H, border H = 1 ∧ x K^(n+1) ∣ P-H^3 := by
  induction n with
  | zero =>
    exact ⟨1,map_one _,by rw [zero_add,pow_one]; exact x_dvd (by simp [hp])⟩
  | succ n ih =>
    obtain ⟨H,hH,R,hR⟩ := ih
    let T := MvPolynomial.C (1/3:K)*R
    let V := H+x K^(n+1)*T
    have hv : border V = 1 := by simp [V,hH]
    have hz : x K ∣ R-T*(V^2+V*H+H^2) := by
      apply x_dvd
      rw [map_sub,map_mul,map_add,map_add,map_mul,map_pow,map_pow,hv,hH]
      simp only [map_mul,hv,hH,border_C]
      have h3 : C (1/3:K)*3 = 1 := by
        rw [← map_ofNat (C : K →+* K[X]),← map_mul]; norm_num
      linear_combination -border R*h3
    refine ⟨V,hv,?_⟩
    rw [pow_succ _ (n+1)]
    convert mul_dvd_mul_left (x K^(n+1)) hz using 1
    unfold V
    linear_combination hR

omit [CharZero K] in
theorem jac_order {e f : ℤ} (h : x K^i ∣ R) : x K^i ∣ localJac e f P R := by
  obtain ⟨W,rfl⟩ := h
  have he := localJac_pad (show f-(i:ℤ) ≤ f by omega) e P W
  rw [sub_sub_cancel,Int.toNat_natCast] at he
  exact ⟨_,he⟩

omit [CharZero K] in
theorem jac_cube (H V : Plane K) :
    3*localJac 1 9 H (V*H^4) = H^2*localJac 3 5 (H^3) V := by
  have he := localJac_mul 1 5 4 H V (H^4)
  have hh := localJac_pow 1 1 H H 4
  have hv := localJac_pow 5 1 V H 3
  norm_num [show localJac 1 1 H H = 0 by unfold localJac; ring] at he hh hv
  rw [he,hh,localJac_swap 3 5,localJac_swap 1 5,hv]
  ring

omit [CharZero K] in
theorem source_mod (hU : x K^10 ∣ U-H^3) (hh : border H = 1)
    (hj : localJac 3 5 U V = x K^9*vertical D) :
    x K^10 ∣ 3*localJac 1 9 H (V*H^4)-x K^9*vertical D := by
  have hx := jac_order (P := V) (e := 5) (f := 3) hU
  rw [localJac_sub,localJac_swap 5 3 V U,localJac_swap 5 3 V (H^3),hj,
    neg_sub_neg] at hx
  have hy : x K^10 ∣ x K^9*((H^2-1)*vertical D) := by
    rw [show 10 = 9+1 from rfl,pow_succ]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left (x_dvd (by simp [hh])) _)
  rw [jac_cube]
  convert dvd_add (dvd_mul_of_dvd_right hx (H^2)) hy using 1
  ring

end J2.TripleSpectrum
