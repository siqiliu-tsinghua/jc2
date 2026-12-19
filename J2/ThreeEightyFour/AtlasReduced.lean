module

public import J2.ThreeEightyFour.AtlasSecondPower

/-! # The quintic and the quartic obtained by the first reduction -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}


structure Reduced (P Q S I M D N F : Plane K) (z v d e : K) : Prop where
  data : ChainData P Q S I M D z v d e
  near : ∃ T, Axial P Q T z
  far : ∃ H T, DoubleSite P Q H T z v
  right : residual I M = x K^2*N
  left : secondDiff S I M = x K^4*F

theorem Reduced.det (h : Reduced P Q S I M D N F z v d e) : N^2-F*M = x K^5*D := by
  have he := h.data.determinant
  rw [h.left,h.right] at he
  apply mul_left_cancel₀ (pow_ne_zero 4 (X_ne_zero 0 : x K ≠ 0))
  linear_combination he

theorem Reduced.recover_i (h : Reduced P Q S I M D N F z v d e) : I = x K^2*N+y K*M := by
  exact sub_eq_iff_eq_add.mp h.right

theorem Reduced.recover_s (h : Reduced P Q S I M D N F z v d e) : S = x K^4*F+2*y K*x K^2*N+y K^2*M := by
  have hh := h.left
  rw [secondDiff,h.right,residual,residual,h.recover_i] at hh
  linear_combination hh

theorem Reduced.four (h : Reduced P Q S I M D N F z v d e) : x K^4*F = S-2*(y K*I)+y K^2*M := by
  rw [← h.left,secondDiff,residual,residual,residual]
  ring

theorem Reduced.border_det (h : Reduced P Q S I M D N F z v d e) : border N^2 = border F*border M := by
  simpa [sub_eq_zero] using congrArg border h.det

variable [CharZero K]

theorem Reduced.n_size (h : Reduced P Q S I M D N F z v d e) : Bound (dir 1 1) N 5 := by
  have ht := h.data.right_size
  rw [h.right] at ht
  exact strip_x ht (by decide)

theorem Reduced.f_size (h : Reduced P Q S I M D N F z v d e) : Bound (dir 1 1) F 4 := by
  have ht := h.data.diff_size
  rw [h.left] at ht
  exact strip_x ht (by decide)

theorem Reduced.n_order (h : Reduced P Q S I M D N F z v d e) : Bound hor N (-2) := by
  have ht := h.data.residual_i
  rw [h.right] at ht
  exact strip_x ht (by decide)

theorem Reduced.f_order [IsAlgClosed K] (h : Reduced P Q S I M D N F z v d e) : Bound hor F (-2) := by
  have ht := h.data.diff_order
  rw [h.left] at ht
  exact strip_x ht (by decide)

theorem Frame.reduced [IsAlgClosed K] (h : Frame R G S a b c z v w d J)
    (hn : NormRows (fold a b c z w G ^ 2-fold a b c z w R ^ 3) z v d) :
    ∃ I M D N F e, Reduced (fold a b c z w R) (fold a b c z w G) S I M D N F z v d e := by
  obtain ⟨U,V,D,hp⟩ := h.pieces hn
  obtain ⟨I,M,D',e,hc⟩ := hp.chain
  obtain ⟨T,ht⟩ := h.axis
  obtain ⟨H,W,hw⟩ := h.double
  obtain ⟨N,F,hr,hl⟩ := hc.descend ht hw
  exact ⟨I,M,D',N,F,e,hc,h.axis,h.double,hr,hl⟩

end J2.ThreeEightyFour.Atlas
