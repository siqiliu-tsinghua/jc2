module

public import J2.TwoTwentyFour.Fourth.Frame

/-! # The degree-five Jacobian on the common fourth and seventh degree table -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour.Fourth
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {e : ℕ} {a b c d t w l J : K}

def rhs (J t A B D E : K) : Plane K :=
  let L := x K-y K-C t
  C J*x K*L^4+C A*L^3+C B*L^2+C D*L+C E

structure Model (P Q : Plane K) (J t A B D E : K) : Prop where
  left : Box P 4
  right : Box Q 7
  jn : J ≠ 0
  equation : jac P Q = rhs J t A B D E

theorem undo {U V : Plane K} (hp : Bound (dir 1 0) U 8) (hq : Bound (dir 1 0) V 14) :
    x K*jac (reindex (dir 1 0) 8 1 U) (reindex (dir 1 0) 14 1 V) =
      reindex (dir 1 0) 22 1 (localJac 8 14 U V) := by
  have hw : dir 1 0 = inward 0 (-1) := by funext t; simp [inward]
  rw [hw] at hp hq ⊢
  have ht := reindex_inward hp hq 8 14
  rw [neg_one_mul,neg_one_mul,neg_add_cancel,neg_add_cancel,Int.cast_neg,Int.cast_one,
    neg_one_mul,map_neg,show (8+14+0:ℤ) = 22 by decide] at ht
  rw [← neg_inj,← ht,jac,localJac,radial,radial,Int.cast_zero]
  ring

variable [CharZero K]

theorem Input.back_jac (h : Input P Q a b c d w l J) :
    jac (back a b c d 4 P) (back a b c d 7 Q) =
      C J*(x K^4*y K-C (d*a+b*c)*x K^3-C c*x K^2-C (a⁻¹*b)*x K+C a⁻¹) := by
  have he : localJac 8 14 (moved a b c d 4 P) (moved a b c d 7 Q) =
      C J*(x K^17*y K^1) + C (-J*(d*a+b*c))*(x K^18*y K^0) +
      C (-J*c)*(x K^19*y K^0) + C (-J*(a⁻¹*b))*(x K^20*y K^0) +
      C (J*a⁻¹)*(x K^21*y K^0) := by
    have hd : pderiv 1 (drift a b c d) = 1 := by
      obtain ⟨G,hg⟩ := drift_move a b c d
      simp [hg,moveY,along_dy,y]
    rw [moved,moved,localJac_subst_y,h.outer_jac,hd]
    simp only [map_mul,subst_C,map_pow,subst_x,subst_y,drift,map_neg,map_add]
    ring
  apply mul_left_cancel₀ (show x K ≠ 0 from X_ne_zero _)
  have hp : Bound (dir 1 0) (moved a b c d 4 P) 8 := h.left.upper h.an
  have hq : Bound (dir 1 0) (moved a b c d 7 Q) 14 := h.right.upper h.an
  change x K*jac (reindex (dir 1 0) 8 1 _) (reindex (dir 1 0) 14 1 _) = _
  rw [undo hp hq,he,map_add,map_add,map_add,map_add,reindex_xy,reindex_xy,reindex_xy,
    reindex_xy,reindex_xy]
  norm_num
  ring

theorem Input.model (h : Input P Q a b c d w l J) :
    ∃ (A B D E : K), Model (out a b c d w l 4 P) (out a b c d w l 7 Q)
      (J*((w^4)⁻¹)^5) (offset w l) A B D E := by
  let r := (w^4)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (pow_ne_zero _ h.wn)
  refine ⟨-J*(d*a+b*c)*r^4,-J*c*r^3,-J*(a⁻¹*b)*r^2,J*a⁻¹*r,
    h.left.box h.an h.wn,h.right.box h.an h.wn,mul_ne_zero h.jn (pow_ne_zero _ hr),?_⟩
  have hd : jac (line w l) (x K) = C r := by
    simp [jac,line,x,y,r]
  rw [out,out,jac_subst,hd,h.back_jac]
  simp only [rhs,r,map_mul,map_sub,map_add,map_neg,map_pow,subst_x,subst_y,subst_C,line]
  ring

end J2.TwoTwentyFour.Fourth
