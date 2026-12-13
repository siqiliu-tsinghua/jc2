module

public import J2.TwoTwentyFour.Fourth.Source
public import J2.OneTwentySix.Edge

/-! # Normalization by simultaneous dilation and one output shear -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Fourth
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {e : ℕ} {J t A B D E : K}

variable {r u v : K}

theorem Box.scale (h : Box P e) (hr : r ≠ 0) (hu : u ≠ 0) :
    Box (dilate r r u P) e := by
  refine ⟨h.left.dilate _ _ _,h.right.dilate _ _ _,?_⟩
  rw [entry_dilate]
  exact mul_ne_zero (mul_ne_zero hu (mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ hr))) h.edge

theorem Model.scale (h : Model P Q J t A B D E) (hr : r ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    Model (dilate r r u P) (dilate r r v Q)
      (u*v*r^7*J) (t/r) (u*v*r^5*A) (u*v*r^4*B) (u*v*r^3*D) (u*v*r^2*E) := by
  refine ⟨h.left.scale hr hu,h.right.scale hr hv,
    mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) (pow_ne_zero _ hr)) h.jn,?_⟩
  have he : subst (C r*x K) (C r*y K) (x K-y K-C t) = C r*(x K-y K-C (t/r)) := by
    rw [map_sub,map_sub,subst_x,subst_y,subst_C,mul_sub,← map_mul,mul_div_cancel₀ _ hr,mul_sub]
  rw [dilate,dilate,jac_C_mul_left,jac_C_mul_right,jac_subst,h.equation,jac_C_mul_left,
    jac_C_mul_right,jac_x]
  simp only [rhs,map_add,map_mul,map_pow,subst_C,subst_x,he,y,pderiv_X_self]
  ring

theorem Model.clean (h : Model P Q J t A B D E) :
    Model P (Q-C (entry Q 4 4)*P) J t A B D E := by
  have he : entry P 7 7 = 0 := h.left.off (by decide)
  refine ⟨h.left,⟨h.right.left.sub ((h.left.left.C_mul _).mono (by decide)),
    h.right.right.sub ((h.left.right.C_mul _).mono (by decide)),?_⟩,h.jn,?_⟩
  · rw [entry_sub,entry_scale,he,mul_zero,sub_zero]
    exact h.right.edge
  rw [jac_sub_right,jac_C_mul_right,jac_self,mul_zero,sub_zero,h.equation]

structure Normal (P Q : Plane K) (J t A B D E : K) : Prop extends Model P Q J t A B D E where
  p : entry P 4 4 = 1
  q : entry Q 7 7 = 1
  a : entry P 3 2 = 1
  z : entry Q 4 4 = 0

theorem Model.normalize [IsAlgClosed K] (h : Model P Q J t A B D E) (hn : entry P 3 2 ≠ 0) :
    ∃ (U V : Plane K) (j s a b d e : K), Normal U V j s a b d e := by
  have hp := h.left.edge
  have hq := h.right.edge
  obtain ⟨r,he⟩ := IsAlgClosed.exists_pow_nat_eq (entry P 3 2 / entry P 4 4) (by decide : 0 < 3)
  have hr : r ≠ 0 := by
    intro hz
    exact div_ne_zero hn hp (by rw [← he,hz]; norm_num)
  have h' := h.scale hr (inv_ne_zero (mul_ne_zero (pow_ne_zero 8 hr) hp))
    (inv_ne_zero (mul_ne_zero (pow_ne_zero 14 hr) hq))
  have ht : entry (dilate r r (r^8*entry P 4 4)⁻¹ P) 4 4 = 1 := by
    rw [entry_dilate]; field_simp
  refine ⟨_,_,_,_,_,_,_,_,h'.clean,ht,?_,?_,?_⟩
  · rw [entry_sub,entry_scale,h'.left.off (i := 7) (j := 7) (by decide),mul_zero,sub_zero,entry_dilate]
    field_simp
  · rw [entry_dilate]
    field_simp
    linear_combination -((eq_div_iff hp).mp he)
  rw [entry_sub,entry_scale,ht,mul_one,sub_self]

end J2.TwoTwentyFour.Fourth
