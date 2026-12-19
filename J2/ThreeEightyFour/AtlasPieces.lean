module

public import J2.ThreeEightyFour.AtlasCut

/-! # A square, its two remainders and a determinant -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

structure Pieces (P Q S U V D : Plane K) (z v d : K) : Prop where
  zn : z ≠ 0
  vn : v ≠ 0
  diff : z ≠ v
  dn : d ≠ 0
  first : RayData P 2 d
  second : RayData Q 3 d
  start : border S = bud z v
  small : Bound (dir 1 1) P 16
  large : Bound (dir 1 1) Q 24
  root : Bound (dir 1 1) S 8
  left : P = S^2+2*(x K^9*U)
  right : 2*Q = 2*baseThree S U+3*(x K^18*V)
  det : U^2-S*V = x K^9*D
  norm : NormRows (Q^2-P^3) z v d

def residueFour (S U V D : Plane K) :=
  4*U^3-12*S^2*D+x K^9*(9*V^2-36*U*D)

theorem Pieces.expansion (h : Pieces P Q S U V D z v d) :
    4*(Q^2-P^3) = x K^27*residueFour S U V D := by
  have hq := h.right
  rw [baseThree] at hq
  rw [h.left,residueFour]
  linear_combination (2*Q+(2*(S^3+3*(x K^9*(S*U)))+3*(x K^18*V)))*hq -
    (12*x K^18*S^2+36*x K^27*U)*h.det

theorem Pieces.low (h : Pieces P Q S U V D z v d) :
    Bound hor (residueFour S U V D) (-11) := by
  apply strip_x (m := 27) (B := -38) _ (by decide)
  rw [← h.expansion,← map_ofNat (C : K →+* Plane K)]
  exact h.norm.along.C_mul _

theorem Pieces.cube (h : Pieces P Q S U V D z v d) :
    4*border U^3 = 12*border S^2*border D := by
  have ht : Bound (inward 0 1) (residueFour S U V D) (-1) := by
    apply strip_x (m := 27) (B := -28) _ (by decide)
    rw [← h.expansion,← map_ofNat (C : K →+* Plane K)]
    exact h.norm.bound.C_mul _
  have hh := ht.face_zero (by decide : (-1:ℤ) < 0)
  have he : border (residueFour S U V D) = 0 := by rw [border_eq_col,hh,map_zero]
  simpa [residueFour,sub_eq_zero,map_ofNat] using he

theorem Pieces.square (h : Pieces P Q S U V D z v d) :
    border U^2 = border S*border V := by
  simpa [sub_eq_zero] using congrArg border h.det

variable [CharZero K]

theorem Pieces.seven (h : Pieces P Q S U V D z v d) : Bound (dir 1 1) U 7 := by
  have hh := h.small.sub (show Bound (dir 1 1) (S^2) 16 from h.root.pow 2)
  rw [h.left,add_sub_cancel_left,← map_ofNat (C : K →+* Plane K)] at hh
  exact strip_x (unscale (by norm_num : (2:K) ≠ 0) hh) (by decide)

theorem Pieces.six (h : Pieces P Q S U V D z v d) : Bound (dir 1 1) V 6 := by
  have hh : Bound (dir 1 1) (baseThree S U) 24 := by
    rw [baseThree,← map_ofNat (C : K →+* Plane K)]
    exact (h.root.pow 3).add ((((bound_x K _).pow 9).mul (h.root.mul h.seven)).C_mul _)
  have hu := (h.large.C_mul (2:K)).sub (hh.C_mul (2:K))
  rw [map_ofNat,h.right,add_sub_cancel_left,← map_ofNat (C : K →+* Plane K)] at hu
  exact strip_x (unscale (by norm_num : (3:K) ≠ 0) hu) (by decide)

theorem Pieces.five (h : Pieces P Q S U V D z v d) : Bound (dir 1 1) D 5 := by
  have hh := (h.seven.pow 2).sub (h.root.mul h.six)
  rw [h.det] at hh
  exact strip_x hh (by decide)

theorem Frame.pieces (h : Frame R G S a b c z v w d J)
    (hn : NormRows (fold a b c z w G ^ 2-fold a b c z w R ^ 3) z v d) :
    ∃ U V D, Pieces (fold a b c z w R) (fold a b c z w G) S U V D z v d := by
  have hs : border S ≠ 0 := by rw [h.start,bud_eq]; exact pow_ne_zero _ (twig_ne _ _)
  obtain ⟨U,hu⟩ := cut_one h.square
  obtain ⟨V,hv⟩ := cut_two hu hs (by rw [h.start,border_fold h.mate]) hn.divides
  obtain ⟨D,he⟩ := cut_three hu hv hs hn.divides
  exact ⟨U,V,D,h.zn,h.vn,h.diff,h.dn,h.first,h.second,h.start,h.small,h.large,h.root,
    hu,hv,he,hn⟩

end J2.ThreeEightyFour.Atlas
