module

public import J2.Cover.Full
public import J2.Residue.CrossingShift
public import J2.Residue.Column
public import J2.Moment.Turn

/-! # The sharp horizontal pole gives separate bounds in both variables -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue

variable {K : Type*} [Field K] {P Q H : Plane K} {z : K}
    {r s g A q B M u D c k : ℕ}

theorem Moment.Box.centered (h : Moment.Box P M B) (t : K) :
    Moment.Box (center t P) M B :=
  ⟨h.left.subst (bound_x _ _) (bound_center (by decide) _),shift_bound h.right _⟩

/-- Sharp decay and a unique horizontal pole give a rectangular bound in
both coordinates. No constant leading coefficient in Y is assumed. -/
theorem Branch.sharp_box [CharZero K] [IsAlgClosed K]
    (h : Branch P Q H z g r s M B u 1 D c k)
    (t : Centered P Q r s A B q) (hq : A ≤ q+B) (hw : u*B = A)
    (pole : ∀ {R : Plane K} {L : Polynomial K}, Top (axis 1) P (↑(r*B:ℕ)) →
      Fraction P Q (r*B) L R → L*slice P (r*B) ≠ 0 →
      slice R (r*B-1) ≠ 0 ∧ (L*slice P (r*B)).rootMultiplicity 0 ≤
        (slice R (r*B-1)).rootMultiplicity 0 + u) :
    ∃ U V J, Poles.Face r s D c B U V (GD.unitLeading (col H)) J ∧
      Moment.Box U (r*D) (r*B) ∧ Moment.Box V (s*D) (s*B) ∧
      (slice U (r*B)).natDegree = r*D ∧
      ∀ w : K, w ≠ 0 → (slice U (r*B)).rootMultiplicity w = (slice P (r*B)).rootMultiplicity w := by
  obtain ⟨T,hT⟩ := t.toNormal.horizontal_data
  have hp := hT.minimal.horizontal hT.left
  have hs := hT.minimal.horizontal_right hT.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (Nat.mul_pos h.degrees.left_pos hT.pos) hs.bound
  have hne := hT.top_orders.1
  have ha := pow_ne_zero n hne
  obtain ⟨hn,hord⟩ := pole hp hr (mul_ne_zero ha hne)
  obtain ⟨p,ht,h₁,h₂⟩ := hT.crossing_shift (hT.only_center t hq) h.edge.up hw hr ha hn
    hord h.leading_left.bound h.leading_right.bound
  obtain ⟨a,e,J,ha',_,hf⟩ := Cover.face_coordinates h
  let U := MvPolynomial.C a*reindex (mixed u 1) (↑(r*D:ℕ)) 1 P
  have hy : Bound (axis 1) U (↑(r*B:ℕ)) := (reindex_y _ hp.bound).C_mul _
  have hx : Bound (axis 0) (translateY p U) (↑(r*D:ℕ)) := by
    unfold U
    rw [translateY,map_mul,subst_C]
    exact h₁.C_mul a
  have he : U = MvPolynomial.C a*centerFace (mixed u 1) (↑(r*D:ℕ)) 1 0 P := by
    simp [U,centerFace]
  have hu := h.leading_left.bound
  rw [Nat.cast_one] at hu
  refine ⟨translateY p U,_,_,hf.move ht,⟨hx,hy.translateY _⟩,⟨?_,?_⟩,?_,?_⟩
  · rw [translateY,map_mul,subst_C]
    exact h₂.C_mul e
  · exact Bound.translateY ((reindex_y _ hs.bound).C_mul _) _
  · refine le_antisymm (hx.slice_degree (by simp)) (le_natDegree_of_ne_zero ?_)
    rw [hy.translateY_top p,he]
    apply Bound.center_vertex (u := u) (E := r*D) hu hp.bound
      (mem_face_iff.mp t.left.mem).1 ha' 0
    rw [← hw,mul_left_comm u r B,add_comm]
  intro w hn'
  rw [hy.translateY_top p,he]
  apply Bound.center_order (u := u) (E := r*D) hu hp.bound ha' _ _ hn'
  have hf' : border U = GD.unitLeading (col H)^r := hf.first
  rw [← he,slice_border,hf',← hf.degree,← natDegree_pow,coeff_natDegree,
    (hf.monic.pow _).leadingCoeff]

end J2
