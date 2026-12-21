module

public import J2.TwentyFour396.Reduce
import J2.Opposite.Step

/-! # Keeping both support bounds when selecting the cubic split -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial Residue Poles Opposite PairColumns

variable {K : Type*} [Field K] {P Q H : Plane K} {z a : K} {r p j w : ℕ}

structure Box (P : Plane K) (r : ℕ) : Prop where
  finite : Bound (inward 3 1) P (-((9:ℤ)*r))
  far : Bound (dir 1 1) P (27*(r:ℤ))

set_option maxHeartbeats 1900000 in
private theorem marks_bound : ∀ l ∈ marks 72 27 9 1,
    (l.p = 1 ∧ l.k = 2 ∧ l.w = 18) ∨ (l.p = 2 ∧ l.k = 5 ∧ l.w = 9) := by
  have hs : (marks 72 27 9 1).all (fun l => decide ((l.p = 1 ∧ l.k = 2 ∧ l.w = 18) ∨
      (l.p = 2 ∧ l.k = 5 ∧ l.w = 9))) = true := by decide +kernel
  exact fun l hl => of_decide_eq_true (List.all_eq_true.mp hs _ hl)

private theorem box (h : Bound (mixed 3 1) P (↑(r*9:ℕ)))
    (hu : Bound (axis 1) P (↑(r*27:ℕ)))
    (hr : Bound (reverseDir p j) P (↑(r*w:ℕ)))
    (hm : (p = 1 ∧ j = 2 ∧ w = 18) ∨ (p = 2 ∧ j = 5 ∧ w = 9)) (α : K) :
    Box (MvPolynomial.C α*reindex (mixed 3 1) (↑(r*9:ℕ)) 1 P) r := by
  refine ⟨by simpa [mul_comm] using Cover.original_bound h α,?_⟩
  apply Bound.C_mul
  intro m ht
  obtain ⟨i,hi,rfl⟩ := reindex_hit ht
  have hj := hr _ hi
  have hk := hu _ hi
  rw [wt_axis] at hk
  rw [reverseDir,wt_dir] at hj
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h _ hi)),wt_mixed]
  rcases hm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

variable [CharZero K]

private theorem centered_move (h : Centered P Q 3 4 72 27 72)
    (g : Branch (shift a P) (shift a Q) H z 99 3 4 72 27 3 1 9 2 24) :
    Centered (shift a P) (shift a Q) 3 4 72 27 72 := by
  refine ⟨⟨g.minimal,g.degrees,h.gt,?_,?_⟩,h.heavy,?_,?_⟩
  · rw [leading,g.degrees.left,← h.data.left,(shift_face (top_ordinary
      (nonzero_of_jac_ne h.minimal.keller.swap.jac_ne)) (by decide) a).2]
    exact h.left
  · rw [leading,g.degrees.right,← h.data.right,(shift_face (top_ordinary
      (nonzero_of_jac_ne h.minimal.keller.jac_ne)) (by decide) a).2]
    exact h.right
  · rw [stripe,(shift_face (h.minimal.horizontal h.left) (by decide) a).2]
    exact h.lower
  · rw [stripe,(shift_face (h.minimal.horizontal_right h.right) (by decide) a).2]
    exact h.lower_right

variable [IsAlgClosed K]

theorem frame (h : Routed P Q H z 3 4 72 27 72 27 3 1 9 2 24 ⟨72,9,[]⟩) :
    ∃ U V R L J w, Stage U V R (GD.unitLeading (col H)) L J w ∧ Box U 3 ∧ Box V 4 := by
  obtain ⟨F,a,G,p,j,w,e,_,hm⟩ := h.reverse
  have hr := marks_bound _ hm
  have g := shift_branch h.toBranch a
  have hc := centered_move h.centered g
  have hp := g.minimal.horizontal hc.left
  have hq := g.minimal.horizontal_right hc.right
  obtain ⟨α,β,J,hα,hβ,hg⟩ := Cover.face_coordinates g
  have hs : Series ((shift a Q)^1) ((shift a P)^2)
      ((MvPolynomial.C β*reindex (mixed 3 1) 36 1 (shift a Q))^1)
      ((MvPolynomial.C α*reindex (mixed 3 1) 27 1 (shift a P))^2) 108 3 1 21 :=
    RatioMoment.powers_series hq g.leading_right.bound g.leading_left.bound
    g.edge.pos hβ hα (by
      intro n
      rw [slice_border,map_pow,hg.second,← show (((GD.unitLeading (col H))^4)^n).natDegree =
        n*(4*27) by rw [natDegree_pow,natDegree_pow,hg.degree],coeff_natDegree]
      exact ((hg.monic.pow 4).pow n).leadingCoeff)
      (n := 1) (p := 2) (e := 21) (by decide) rfl
  obtain ⟨R,L,w,ht⟩ := reduce_at g hc hg hs
  exact ⟨_,_,R,L,_,w,ht,box g.leading_left.bound hp.bound e.first.bound hr α,
    box g.leading_right.bound hq.bound e.second.bound hr β⟩

end J2.TwentyFour396
