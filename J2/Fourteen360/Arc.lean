module

public import J2.Fourteen360.Homogeneous
public import J2.Residue.Lead

/-! # Lifting the nonzero light point to a polynomial arc -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Cluster
open Five357 (disc quad line push Pull)

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

private theorem moves (P U V : Plane K) :
    U-V ∣ subst (x K) U P - subst (x K) V P := by
  rw [P.as_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro d hd
  rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,← mul_sub,← mul_sub]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _) _

private theorem simple {β t : K} (hβ : β*t = -1)
    (hf : border P = Polynomial.X^5*(1+Polynomial.C β*Polynomial.X)) (n : ℕ) :
    ∃ V : Plane K, Bound (axis 1) V 0 ∧ border V = Polynomial.C t ∧
      x K^n ∣ subst (x K) V P := by
  obtain ⟨R,hR⟩ := x_dvd (show border (P-y K^5*(1+C β*y K)) = 0 by simp [hf])
  have he (V : Plane K) : subst (x K) V P = V^5*(1+C β*V)+x K*subst (x K) V R := by
    rw [sub_eq_iff_eq_add.mp hR]
    simp [add_comm]
  have hz : (1:Polynomial K)+Polynomial.C β*Polynomial.C t = 0 := by
    rw [← map_mul,hβ,map_neg,map_one,add_neg_cancel]
  induction n with
  | zero => exact ⟨C t,bound_C _ _,border_C _,by simp⟩
  | succ n ih =>
    obtain ⟨V,hv,hb,hd⟩ := ih
    let u := (β*t^5)⁻¹
    let U := V-C u*subst (x K) V P
    have hu : border U = Polynomial.C t := by simp [U,he,hb,hz]
    have hx : x K^n ∣ U-V := by
      rw [show U-V = -(C u*subst (x K) V P) by unfold U; ring]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right hd _)
    have ht : x K ∣ 1-C u*C β*U^5 := by
      have hne : β*t^5 ≠ 0 := by
        have h₁ : β*t ≠ 0 := by rw [hβ]; simp
        exact mul_ne_zero (left_ne_zero_of_mul h₁) (pow_ne_zero _ (right_ne_zero_of_mul h₁))
      apply x_dvd
      rw [map_sub,map_mul,map_mul,map_pow,map_one,border_C,border_C,hu,← map_pow,← map_mul,
        ← map_mul,mul_assoc,show u*(β*t^5) = 1 from inv_mul_cancel₀ hne,map_one,sub_self]
    refine ⟨U,hv.sub (((show Bound (dir 0 0) P 0 by intro m hm; simp [wt_dir]).subst
      (bound_x K (axis 1)) hv).C_mul u),hu,?_⟩
    have hd' : x K ∣ 1+C β*V := x_dvd (by simp [hb,hz])
    rw [show subst (x K) U P =
        (1-C u*C β*U^5)*subst (x K) V P +
        (1+C β*V)*(U^5-V^5)+x K*(subst (x K) U R-subst (x K) V R) by
      rw [he,he]
      unfold U
      rw [he]
      ring,pow_succ']
    exact dvd_add (dvd_add (mul_dvd_mul ht hd) (mul_dvd_mul hd' (hx.trans
      (sub_dvd_pow_sub_pow _ _ _)))) (mul_dvd_mul_left _ (hx.trans (moves R _ _)))

theorem arc {β : K} (hβ : β ≠ 0) (δ a b c : K) :
    ∃ p : Polynomial K, p.eval 0 ≠ 0 ∧
      x K^4 ∣ subst (x K) (x K^4*y K+along p) (projected δ β a b c) := by
  have hf : border (projected δ β a b c) = Polynomial.X^5*(1+Polynomial.C β*Polynomial.X) := by
    simp [projected,quad]
    ring
  obtain ⟨V,hv,hb,hd⟩ := simple (show β*(-β⁻¹) = -1 by rw [mul_neg,mul_inv_cancel₀ hβ]) hf 4
  obtain ⟨p,rfl⟩ := hv.of_along
  rw [border_along,Polynomial.C_inj] at hb
  refine ⟨p,by rw [hb]; exact neg_ne_zero.mpr (inv_ne_zero hβ),?_⟩
  apply (dvd_sub_left hd).mp
  exact dvd_trans (by rw [add_sub_cancel_right]; exact dvd_mul_right _ _)
    (moves _ _ _)

end J2.Fourteen360
