module

public import J2.HeavyRoot

/-! # Translating a heavy horizontal root to the origin -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q H : Plane K} {A B r s M : ℕ}

abbrev stripe (P : Plane K) (B : ℕ) := face (axis 1) B P

theorem MonoAt.stripe_top (h : MonoAt (leading P) A B) :
    Top (axis 0) (stripe P B) A := by
  have hi := (mem_face_iff.mp h.mem).1
  apply top_of_mem _ (mem_face_iff.mpr ⟨hi,by simp⟩) (by simp)
  intro m hm
  obtain ⟨hm',hy⟩ := mem_face_iff.mp hm
  have hd := degree_mem hm'
  rw [degree_pair,h.leading_degree] at hd
  rw [wt_axis] at hy ⊢
  omega

theorem stripe_translate (h : Bound (axis 1) P B) (c : K) :
    stripe (translateX c P) B = translateX c (stripe P B) := by
  have hu : IsWeightedHomogeneous (axis 1) (x K+C c) (axis 1 0) :=
    (isWeightedHomogeneous_X _ _ _).add (isWeightedHomogeneous_C (axis 1) c)
  have hv := isWeightedHomogeneous_X K (axis 1) 1
  unfold stripe translateX
  rw [h.face_subst (bound_of_homogeneous hu) (bound_of_homogeneous hv),
    hu.weightedHomogeneousComponent_same,hv.weightedHomogeneousComponent_same]

theorem leading_translate (c : K) (he : (translateX c P).totalDegree = P.totalDegree) :
    leading (translateX c P) = leading P := by
  have hu := (bound_x K ordinary).add ((bound_C ordinary c).mono (by simp [ordinary]))
  have hv := bound_y K ordinary
  have hf : face ordinary (ordinary 0) (x K + C c) = x K := by
    rw [map_add,(bound_C ordinary c).face_zero (by simp [ordinary] : 0 < ordinary 0),
      add_zero,(isWeightedHomogeneous_X K ordinary 0).weightedHomogeneousComponent_same]
  unfold leading
  rw [he,translateX,(ordinary_bound P).face_subst hu hv,hf,
    (isWeightedHomogeneous_X K ordinary 1).weightedHomogeneousComponent_same,subst_id]

variable [CharZero K]

theorem Normal.translate (h : Normal P Q r s A B) (c : K) :
    Normal (translateX c P) (translateX c Q) r s A B := by
  have hu := (bound_x K ordinary).add ((bound_C ordinary c).mono (by simp [ordinary]))
  obtain ⟨h',e,f⟩ := h.minimal.affine (translateX_keller c) hu (bound_y K ordinary)
  refine ⟨h',?_,h.gt,?_,?_⟩
  · unfold translateX; rw [e,f]; exact h.data
  · rw [leading_translate c e]; exact h.left
  · rw [leading_translate c f]; exact h.right

theorem Normal.horizontal_power (h : Normal P Q r s A B) :
    CommonPower (axis 1) B (stripe P (r*B)) (stripe Q (s*B)) r s := by
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  unfold stripe
  rw [Nat.cast_mul] at hp hq
  rw [Nat.cast_mul,Nat.cast_mul]
  exact h.minimal.keller.commonPower (Nat.cast_pos.mpr h.pos) h.data.left_pos h.data.right_pos
    h.data.coprime hp hq (h.minimal.keller.gap h.minimal.bad hp hq (by simp : 0 < axis 1 1))

theorem Normal.mother (h : Normal P Q r s A B) :
    ∃ (H : Plane K) (c d : K), H ≠ 0 ∧ IsWeightedHomogeneous (axis 1) H B ∧
      HasAux (axis 1) H ∧ (row H).natDegree = A ∧ c ≠ 0 ∧ d ≠ 0 ∧
      stripe P (r*B) = C c * H^r ∧ stripe Q (s*B) = C d * H^s := by
  obtain ⟨H,c,d,hn,hw,hc,hd,he,hf⟩ := h.horizontal_power
  have hp := h.minimal.horizontal h.left
  have ha : HasAux (axis 1) (stripe P (r*B)) :=
    h.minimal.keller.aux hp (Nat.cast_pos.mpr (Nat.mul_pos h.data.left_pos h.pos))
      (by simp [axis])
  rw [he] at ha
  have ht := h.left.stripe_top
  rw [he] at ht
  have ha' := ht.unique (((row_top hw hn).pow r).C_mul hc)
  rw [Nat.cast_mul] at ha'
  have hr : (r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr h.data.left_pos.ne'
  have heq := mul_left_cancel₀ hr ha'
  exact ⟨H,c,d,hn,hw,ha.of_power hn hc h.data.left_pos,by omega,hc,hd,he,hf⟩

/-- The chosen origin realizes the left endpoint of the highest Y row. -/
structure Centered (P Q : Plane K) (r s A B M : ℕ) : Prop extends Normal P Q r s A B where
  heavy : B < M
  lower : Top (-axis 0) (stripe P (r*B)) (-(↑(r*M : ℕ)))
  lower_right : Top (-axis 0) (stripe Q (s*B)) (-(↑(s*M : ℕ)))

theorem Normal.center [IsAlgClosed K] (h : Normal P Q r s A B) :
    ∃ (c : K) (M : ℕ), Centered (translateX c P) (translateX c Q) r s A B M := by
  obtain ⟨H,c,d,hn,hw,ha,hdeg,hc,hd,he,hf⟩ := h.mother
  obtain ⟨z,hz⟩ := heavy_row hn hw ha (hdeg.symm ▸ h.gt)
  have hl := translateX_bottom z hw hn
  refine ⟨z,_,h.translate z,hz,?_,?_⟩
  · rw [stripe_translate (h.minimal.horizontal h.left).bound,he,map_mul,map_pow,
      show translateX z (C c) = C c from subst_C _ _ _,Nat.cast_mul,← mul_neg]
    exact (hl.pow r).C_mul hc
  · rw [stripe_translate (h.minimal.horizontal_right h.right).bound,hf,map_mul,map_pow,
      show translateX z (C d) = C d from subst_C _ _ _,Nat.cast_mul,← mul_neg]
    exact (hl.pow s).C_mul hd

omit [CharZero K] in
theorem Centered.le (h : Centered P Q r s A B M) : M ≤ A := by
  have hw := h.left.stripe_top.width h.lower
  exact Nat.le_of_mul_le_mul_left (by omega : r*M ≤ r*A) h.data.left_pos

end J2
