module

public import J2.Thirteen.Amplitude
public import J2.Thirteen.Binomial
public import J2.GD.IntegralVariation
public import J2.TwoRoots.Bracket
public import J2.Local.Improve

/-! # The first and third deformation equations for the 2 to 5 angle -/

@[expose] public section
noncomputable section
namespace J2.Thirteen
open Polynomial GD Residue

variable {K : Type*} [Field K] {P Q H G R B V : Plane K} {m N i : ℕ} {v z J : K}
variable {A D U W S T : K[X]} {p q L : K}

theorem row_one (h : localJac 2 5 P Q = x K^0*vertical (C J)) :
    (2-↑(1:ℕ):K[X])*coeffX P 1*derivative (border Q)-5*derivative (coeffX P 1)*border Q+
      2*border P*derivative (coeffX Q 1)-(5-↑(1:ℕ):K[X])*derivative (border P)*coeffX Q 1 = 0 := by
  have hh := congrArg (fun Z => coeffX Z 1) h
  rw [coeffX_x_vertical] at hh
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hh
  norm_num at hh ⊢
  linear_combination hh

theorem row_three (h : localJac 2 5 P Q = x K^0*vertical (C J))
    (hp : coeffX P 1 = 0) (hq : coeffX Q 1 = 0) :
    (2-↑(3:ℕ):K[X])*coeffX P 3*derivative (border Q)-5*derivative (coeffX P 3)*border Q+
      2*border P*derivative (coeffX Q 3)-(5-↑(3:ℕ):K[X])*derivative (border P)*coeffX Q 3 = 0 := by
  have hh := congrArg (fun Z => coeffX Z 3) h
  rw [coeffX_x_vertical] at hh
  simp only [localJac,coeffX_sub,coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeffX_dy,coeffX_radial] at hh
  norm_num [hp,hq] at hh ⊢
  linear_combination hh

variable [CharZero K]

theorem first_terms (ha : 2 ≤ A.natDegree) (h₀ : A.coeff 0 = 0)
    (h₁ : U.coeff 0 = 0) (h₂ : U.natDegree < A.natDegree)
    (hn : J ≠ 0) (he : 2*A*derivative D-5*derivative A*D = C J)
    (hl : (2-↑(1:ℕ):K[X])*U*derivative D-5*derivative U*D+
      2*A*derivative W-(5-↑(1:ℕ):K[X])*derivative A*W = 0) :
    U = 0 ∧ ∃ c : K, W = C c*A^2 := by
  let S := 5*D*U-2*A*W
  have ht : theta 3 1 A S = -(3:K[X])*C J*(X*U) := by
    apply variation_theta (i := 1) (r := 2) (s := 5) (by decide) <;> first | exact_mod_cast he | exact_mod_cast hl
  obtain ⟨k,c,hk⟩ := integral_variation (N := S) (d := 0) (by omega : 0 < A.natDegree)
    (by decide : 0 < 3) h₀ (by decide) (by simp) (by
      rw [ht,show (-3:K[X])*C J = C (-3*J) by rw [map_mul,map_neg,map_ofNat]]
      refine (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
      rw [natDegree_X];omega)
  have hv := congrArg (eval (0:K)) hk
  rw [coeff_zero_eq_eval_zero] at h₀ h₁
  simp [S,h₀,h₁] at hv
  subst k
  rw [map_zero,zero_mul,zero_add] at hk
  rw [hk,theta_eq] at ht
  norm_num [derivative_mul,derivative_pow,map_ofNat] at ht
  have hu : U = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (-3:K[X]) ≠ 0 by norm_num)
      (C_ne_zero.mpr hn)) X_ne_zero)
    linear_combination -ht
  refine ⟨hu,-c/2,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (show (2:K[X]) ≠ 0 by norm_num)
    (ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)))
  unfold S at hk
  rw [hu,mul_zero] at hk
  have hh : 2*C (-c/2) = -C c := by
    rw [← map_ofNat C,← map_mul,show 2*(-c/2) = -c by ring,map_neg]
  linear_combination -hk-A^3*hh

theorem third_terms (ha : 2 ≤ A.natDegree) (h₀ : A.coeff 0 = 0)
    (h₁ : X^2 ∣ U) (h₂ : U.natDegree ≤ A.natDegree+1) (h₃ : W.coeff 0 = 0)
    (he : 2*A*derivative D-5*derivative A*D = C J)
    (hl : (2-↑(3:ℕ):K[X])*U*derivative D-5*derivative U*D+
      2*A*derivative W-(5-↑(3:ℕ):K[X])*derivative A*W = 0) :
    ∃ k c : K, 5*D*U-2*A*W = C k*X^2+C c*A^2 ∧
      C J*U = -C k*(X^2*derivative A-X*A) := by
  let S := 5*D*U-2*A*W
  have ht : theta 2 1 A S = -(2:K[X])*C J*(X*U) := by
    apply variation_theta (i := 3) (r := 2) (s := 5) (by decide) <;> first | exact_mod_cast he | exact_mod_cast hl
  have hs : X^2 ∣ S := by
    refine dvd_sub (dvd_mul_of_dvd_right h₁ _) ?_
    rw [sq,mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (X_dvd_iff.mpr h₀) (X_dvd_iff.mpr h₃)) _
  obtain ⟨k,c,hk⟩ := quadratic_variation (by omega : 1 < A.natDegree) h₀ hs (by
    rw [ht,show (-2:K[X])*C J = C (-2*J) by rw [map_mul,map_neg,map_ofNat]]
    refine (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_X];omega)
  refine ⟨k,c,hk,?_⟩
  rw [hk,theta_eq] at ht
  norm_num [derivative_mul,derivative_pow,map_ofNat] at ht
  apply mul_left_cancel₀ (mul_ne_zero (show (2:K[X]) ≠ 0 by norm_num) X_ne_zero)
  linear_combination ht

omit [CharZero K] in
theorem proper (h : Amplitude A U 0) (ha : 2 ≤ A.natDegree) : NoResidue A U := by
  obtain ⟨R,hr,he,hd⟩ := h
  refine ⟨R,?_,hd⟩
  by_contra! hn
  rw [show A.natDegree-1 = R.natDegree by omega,coeff_natDegree,zero_mul] at he
  have hh := leadingCoeff_eq_zero.mp he
  rw [hh,natDegree_zero] at hn
  omega

theorem obstruction (ha : 2 ≤ A.natDegree) (hn : J ≠ 0)
    (he : 2*A*derivative D-5*derivative A*D = C J)
    (hs : 5*D*U-2*A*W = C p*X^2+C q*A^2)
    (ht : C J*U = -C p*(X^2*derivative A-X*A))
    (hr : Amplitude ((A^2)^2) (A^2*W-(A*U+U*A)*D) 0)
    (hv : ¬ NoResidue (A^2) (X*D)) : U = 0 := by
  have hd : 2 ≤ (A^2).natDegree := by rw [natDegree_pow];omega
  have h₀ := ((proper hr (by rw [natDegree_pow];omega)).scale (2*J)).sub
    ((NoResidue.differential hd (X^2*D)).scale (-2*p))
  have h₁ : NoResidue ((A^2)^2) (C (5*p)*(A^2*(X*D))) := by
    have hd' : NoResidue ((A^2)^2) (A^3) :=
      ⟨A^3,by rw [natDegree_pow,natDegree_pow,natDegree_pow];omega,by simp⟩
    apply (h₀.sub (hd'.scale (-q*J))).congr
    refine ⟨0,?_⟩
    simp only [map_neg,map_mul,map_ofNat,derivative_mul,derivative_pow,derivative_X]
    norm_num [map_ofNat]
    linear_combination A*C J*hs-A*D*ht-C p*X^2*A*he
  have hp : p = 0 := by
    by_contra hh
    exact hv ((h₁.unscale (mul_ne_zero (by norm_num) hh)).cancel hd)
  rw [hp,map_zero,neg_zero,zero_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (C_ne_zero.mpr hn)

end J2.Thirteen
