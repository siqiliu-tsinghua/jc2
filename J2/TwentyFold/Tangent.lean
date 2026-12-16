module

public import J2.TwentyFold.Trace
public import J2.IntegralAxis.Cramer

/-! # The first variation and the contradiction in the last two rows -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q U V : Plane K} {A B H D E F G R T W Z L : K[X]}
    {a b c d e j u v z w : K} {i k l m n : ℕ}
local notation "∂" => Polynomial.derivative

open IntegralAxis

variable [CharZero K]

theorem wedge (hj : j ≠ 0) (ha : A.natDegree = 14) (hb : B.natDegree ≤ 13)
    (h₁ : X ∣ A) (h₂ : X ∣ D) (h₃ : X ∣ B) (h₄ : X ∣ E)
    (he : 2*A*∂ D-3*∂ A*D = C j*X)
    (ht : 2*A*∂ E+B*∂ D-2*∂ A*E-3*∂ B*D = 0) : B = 0 := by
  let L := 2*A*E-3*D*B
  obtain ⟨c,hc⟩ := remove_top (show (A^2).natDegree = 28 by rw [natDegree_pow,ha]) (by decide) L
  let U := L-C c*A^2
  have hd : X^2 ∣ U := by
    rw [pow_two]
    apply dvd_sub
    · unfold L
      exact dvd_sub (mul_dvd_mul (dvd_mul_of_dvd_right h₁ _) h₄)
        (mul_dvd_mul (dvd_mul_of_dvd_right h₂ _) h₃)
    rw [← pow_two]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h₁ 2) _
  have hu : br 1 2 A U = -2*(C j*X)*B := by
    simp only [br,U,L,derivative_mul,map_sub,derivative_ofNat,
      derivative_pow,Nat.cast_one,Nat.cast_ofNat]
    norm_num [map_ofNat]
    linear_combination A*ht-2*B*he
  have hz : U = 0 := by
    by_contra hn
    have hl := natDegree_le_of_dvd hd hn
    rw [natDegree_X_pow] at hl
    have ht' := br_degree (i := 1) (l := 2)
      (ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)) hn
      (by change U.natDegree ≠ 28 at hc; omega)
    have hv : (br 1 2 A U).natDegree ≤ 14 := by rw [hu]; compute_degree!; omega
    omega
  rw [hz,show br 1 2 A 0 = 0 by simp [br],eq_comm] at hu
  exact (mul_eq_zero.mp hu).resolve_left (mul_ne_zero (by norm_num)
    (mul_ne_zero (C_ne_zero.mpr hj) X_ne_zero))

theorem Rows.first (h : Rows A B H D E F G j (j*u) a d e)
    (hj : j ≠ 0) (s : Sizes A B H D E F) (h₁ : X ∣ A) (h₂ : X ∣ D)
    (h₃ : X ∣ B-C u*∂ A) (h₄ : X ∣ E-C u*∂ D) : B = C u*∂ A := by
  have hb := (natDegree_sub_le B (C u*∂ A)).trans
    (max_le s.db ((natDegree_C_mul_le ..).trans (by rw [natDegree_derivative,s.da])))
  apply sub_eq_zero.mp
  apply wedge hj s.da hb h₁ h₂ h₃ h₄ h.quartic
  have he := congrArg Polynomial.derivative h.quartic
  have ht := h.cubic
  rw [map_mul] at ht
  simp only [map_sub,derivative_mul,derivative_C,derivative_X,derivative_ofNat] at he ⊢
  linear_combination ht - C u*he

theorem Rows.no_zero (h : Rows A 0 H D E F G j b a d e)
    (s : Sizes A 0 H D E F) (he : e ≠ 0) : False := by
  have hv : ∂ H*F = -C e := by
    exact neg_eq_iff_eq_neg.mp (by simpa using h.constant : -(∂ H*F) = C e)
  have hn := hv.trans_ne (neg_ne_zero.mpr (C_ne_zero.mpr he))
  have hd := congrArg natDegree hv
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_neg,natDegree_C] at hd
  have hg : ∂ F = 0 := by
    rw [eq_C_of_natDegree_eq_zero (by omega : F.natDegree = 0),derivative_C]
  have hx := h.square
  rw [hg,derivative_zero] at hx
  have hr : 3*(∂ H*D) = -(∂ A*F)-C a := by linear_combination -hx
  have da := s.da
  have dd := s.dd
  have ht : (3*(∂ H*D)).natDegree ≤ 13 := by rw [hr]; compute_degree!; omega
  rw [← map_ofNat C,natDegree_C_mul (by norm_num),natDegree_mul (left_ne_zero_of_mul hn)
    (ne_zero_of_natDegree_gt (by omega : 0 < D.natDegree))] at ht
  omega

theorem impossible (h : Rows A B H D E F G j (j*u) a d e) (s : Sizes A B H D E F)
    (hj : j ≠ 0) (he : e ≠ 0) (h₁ : X ∣ A) (h₂ : X ∣ D)
    (h₃ : X ∣ B-C u*∂ A) (h₄ : X ∣ E-C u*∂ D) : False := by
  have hb := h.first hj s h₁ h₂ h₃ h₄
  have hu : u = 0 := by
    by_contra hn
    have hd := s.drop h he
    rw [hb,natDegree_C_mul hn,natDegree_derivative,s.da] at hd
    omega
  rw [hu,map_zero,zero_mul] at hb
  subst B
  exact h.no_zero s he

end J2.TwentyFold
