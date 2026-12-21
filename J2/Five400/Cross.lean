module

public import J2.Five400.Pure

/-! # The last chart at the intersection of the two components -/

@[expose] public section
noncomputable section
namespace J2.Five400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T W : Plane K} {f g l A B p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD
open scoped Classical

variable {w t e x₁ x₂ r s : K}




/-- After substitution x ↦ x⁴ y, y ↦ x, changing the new y only affects
terms from the fourth power of x onwards. -/
private theorem move_four (U V H : Plane K) :
    x K^4 ∣ subst (x K^4*U) (x K) H - subst (x K^4*V) (x K) H := by
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add H G h g =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add h g
  | mul_X H i h =>
    rw [map_mul,map_mul]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · change x K^4 ∣ _*subst _ _ (x K)-_*subst _ _ (x K)
      rw [subst_x,subst_x]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    · change x K^4 ∣ _*subst _ _ (y K)-_*subst _ _ (y K)
      rw [subst_y,subst_y,← sub_mul]
      exact dvd_mul_of_dvd_left h _

theorem chart_factor
    (h : y K^n*H = vertical (C b*X^(n+4))+curve (C a*X^5)*R) :
    x K^4 ∣ subst (x K^4*y K) (x K) H := by
  let U : Plane K := MvPolynomial.C (-a)
  let φ := subst (x K^4*U) (x K)
  have hc : φ (curve (C a*X^5)) = 0 := by
    simp only [φ,U,curve,map_add,map_mul,map_pow,vertical_C,vertical_X,subst_x,subst_y,
      subst_C,map_neg]
    ring
  have he := congrArg φ h
  simp only [map_add,map_mul,map_pow,hc,zero_mul,add_zero,vertical_C,vertical_X] at he
  have hh : φ H = x K^4*MvPolynomial.C b := by
    apply mul_left_cancel₀ (pow_ne_zero n (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
    dsimp only [φ] at he ⊢
    rw [subst_y,subst_C,pow_add] at he
    linear_combination he
  apply (dvd_sub_left (show x K^4 ∣ φ H from ⟨_,hh⟩)).mp
  exact move_four (y K) U H

private theorem remove_columns (h : jac (x K^9*P) (x K^4*Q) =
    -(MvPolynomial.C J*x K^12*y K^2)) :
    localJac (-9) (-4) P Q = MvPolynomial.C J*y K^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 12 (show x K ≠ 0 from MvPolynomial.X_ne_zero _))
  simp only [jac,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_pow] at h
  have h₀ : MvPolynomial.pderiv 0 (x K) = 1 := by simp [x]
  have h₁ : MvPolynomial.pderiv 1 (x K) = 0 := by simp [x]
  norm_num [h₀,h₁] at h
  simp only [localJac,radial,Int.cast_neg,Int.cast_ofNat]
  linear_combination -h

theorem Physical.corner (s₀ : Physical H T (C a*X^5) J e)
    (hw : subst (x K^4*y K) (x K) H = x K^4*W) :
    C e*border W*(4*border W-5*(X+C a)*derivative (border W)) = C J*X^2 := by
  let φ := subst (x K^4*y K) (x K)
  have hc : φ (curve (C a*X^5)) = x K^5*(y K+MvPolynomial.C a) := by
    simp only [φ,curve,map_add,map_mul,map_pow,vertical_C,vertical_X,subst_x,subst_y,subst_C]
    ring
  have hJ : jac (x K^4*y K) (x K) = -(x K^4) := by
    rw [jac_swap,jac_x]
    simp [x,y]
  have hj := jac_subst (x K^4*y K) (x K) (curve (C a*X^5)*H)
    (curve (C a*X^5)*T+MvPolynomial.C e*H)
  rw [s₀.eqn,hJ] at hj
  change jac (φ _) (φ _) = φ _ * _ at hj
  change φ H = _ at hw
  rw [map_mul,map_add,map_mul,map_mul,hc,hw,map_mul,map_pow] at hj
  have hs : φ (x K) = x K^4*y K := subst_x ..
  rw [hs,show φ (MvPolynomial.C e) = MvPolynomial.C e from subst_C ..,
    show φ (MvPolynomial.C J) = MvPolynomial.C J from subst_C ..] at hj
  let B := y K+MvPolynomial.C a
  have he : localJac (-9) (-4) (B*W) (x K*B*φ T+MvPolynomial.C e*W) =
      MvPolynomial.C J*y K^2 := by
    apply remove_columns
    rw [show x K^9*(B*W) = x K^5*B*(x K^4*W) by ring,
      show x K^4*(x K*B*φ T+MvPolynomial.C e*W) =
        x K^5*B*φ T+MvPolynomial.C e*(x K^4*W) by ring,hj]
    ring
  have hv := congrArg border he
  norm_num [B,border_localJac,derivative_mul] at hv
  linear_combination hv

end J2.Five400
