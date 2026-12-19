module

public import J2.GD.IntegralVariation

/-! # The two deformations of a terminal 2 to 3 angle in the first row -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {A B U V : K[X]} {J : K}

/-- The determinant of the variation has just two possible terms,
one of degree two and the other a multiple of the square of A. -/
theorem tangent (ha : 0 < A.natDegree) (h₀ : A.coeff 0 = 0)
    (hu : U.natDegree ≤ A.natDegree+1) (hu₀ : X^2 ∣ U) (hv₀ : X ∣ V)
    (hn : J ≠ 0) (he : 2*A*derivative B-3*derivative A*B = C J)
    (hl : U*derivative B-3*derivative U*B+2*A*derivative V-2*derivative A*V = 0) :
    ∃ a b : K, U = C a*(2*X^2*derivative A-2*X*A) ∧
      V = C a*(2*X^2*derivative B-3*X*B)+C b*A := by
  let S := 3*B*U-2*A*V
  have ht : theta 2 1 A S = -(2:K[X])*C J*(X*U) := by
    apply variation_theta (i := 1) (r := 2) (s := 3) (by decide)
    · exact_mod_cast he
    · norm_num
      exact hl
  have hd : X^2 ∣ S := by
    refine dvd_sub (dvd_mul_of_dvd_right hu₀ _) ?_
    rw [sq,mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (X_dvd_iff.mpr h₀) hv₀) _
  obtain ⟨k,c,hk⟩ := integral_variation (N := S) (d := 2) ha (by decide : 0 < 2)
    h₀ (by decide) hd (by
      rw [ht,show (-2:K[X])*C J = C (-2*J) by rw [map_mul,map_neg,map_ofNat]]
      refine (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
      rw [natDegree_X]; omega)
  let a := -k/(2*J)
  let b := -c/2
  have hak : 2*C a*C J = -C k := by
    rw [← map_ofNat C,← map_mul,← map_mul,show 2*a*J = -k by unfold a;field_simp,map_neg]
  have hbc : 2*C b = -C c := by
    rw [← map_ofNat C,← map_mul,show 2*b = -c by unfold b;ring,map_neg]
  have hU : U = C a*(2*X^2*derivative A-2*X*A) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (2:K[X]) ≠ 0 by norm_num)
      (C_ne_zero.mpr hn)) X_ne_zero)
    rw [hk,theta_eq] at ht
    norm_num [derivative_mul,derivative_pow,map_ofNat] at ht
    linear_combination ht - (2*X^3*derivative A-2*X^2*A)*hak
  refine ⟨a,b,hU,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (show (2:K[X]) ≠ 0 by norm_num)
    (ne_zero_of_natDegree_gt ha))
  unfold S at hk
  rw [hU] at hk
  linear_combination -hk - 2*C a*X^2*he - X^2*hak - A^2*hbc

end J2.Eightfold
