module

public import J2.Primitive.Test

/-! # A second heavy point on the same horizontal row gives a second crossing -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Sieve

variable {K : Type*} [Field K] {P Q H : Plane K} {z : K}
  {r s g M B u v D c k A b t lo hi : ℕ}

theorem Branch.height_eq (h : Branch P Q H z g r s M B u v D c k) (w : Normal P Q r s A b)
    (he : u*b = D+v*A) : b ≤ B := by
  have hm := (mem_face_iff.mp w.left.mem).1
  have hv := h.crossing.height
  rw [← h.leading_left.unique h.crossing.top] at hv
  have he' : (u:ℤ)*b-v*A = D := by rw [sub_eq_iff_eq_add]; exact_mod_cast he
  have hh := hv.bound _ (mem_face_iff.mpr ⟨hm,by
    rw [wt_mixed,idx_left,idx_right,mixed_scaled,he',Nat.cast_mul]⟩)
  rw [wt_axis,idx_right] at hh
  exact Nat.le_of_mul_le_mul_left (by omega : r*b ≤ r*B) h.degrees.left_pos

theorem Branch.stripe_bottom (h : Branch P Q H z g r s M B u v D c k) :
    Top (-axis 0) (stripe P (r*B)) (-(↑(r*M:ℕ))) := by
  apply top_of_mem _ (mem_face_iff.mpr ⟨h.corner,by simp⟩) (by simp)
  intro d hd
  obtain ⟨hd,he⟩ := mem_face_iff.mp hd
  have hu := h.leading_left.bound _ hd
  rw [wt_axis] at he
  rw [wt_mixed,he,Nat.cast_mul r D,h.edge.cast_weight,← mixed_scaled] at hu
  rw [wt_neg,wt_axis,neg_le_neg_iff]
  exact le_of_mul_le_mul_left (by omega : (v:ℤ)*↑(r*M:ℕ) ≤ (v:ℤ)*d 0)
    (Nat.cast_pos.mpr h.edge.pos)

variable [CharZero K] [IsAlgClosed K]

theorem Centered.rigid (w : Centered P Q r s A b t)
    (hl : lo ≤ s*(A+b)) (hh : s*(A+b) ≤ hi) :
    ∃ M B u v D c k : ℕ, M ≤ t ∧ B ≤ b ∧
      (⟨A+b,r,s,M,B,u,v,D,c,k⟩ : Candidate) ∈ rigidCases lo hi := by
  obtain ⟨M,B,_,_,hc,hM,hB⟩ := w.crossing
  obtain ⟨u,v,hcop,hc'⟩ := hc.primitive
  obtain ⟨H,z,D,c,k,h⟩ := hc'.branch w.minimal w.data (add_le_add (hM.trans w.le) hB) hcop
  rw [← w.data.right] at hl hh
  have hw := h.candidate w.toNormal hl hh
  have hg := h.chart.gridTree (grid_one _) (grid_one _) le_rfl
  exact ⟨M,B,u,v,D,c,k,hM,hB,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hw,hg⟩,h.rigidTest⟩⟩

omit [IsAlgClosed K] in
theorem Branch.light_others (h : Branch P Q H z g r s M B u v D c k)
    (w : Normal P Q r s A B)
    (hmin : ∀ ⦃F G : Plane K⦄ ⦃t : ℕ⦄, Centered F G r s A B t → A < M+t)
    (a : K) (ha : a ≠ 0) : (slice P (r*B)).rootMultiplicity a < r*B := by
  obtain ⟨T,p,q,hn,hw,⟨U,hu,hj⟩,hdeg,hp,hq,he,hf⟩ := w.mother
  have ht := row_ne hw hn
  have huh : IsWeightedHomogeneous (axis 1) U 1 := by simpa [axis] using hu
  have hc : Clock 1 B (row T) (row U) 1 :=
    ⟨by decide,w.pos,ht,one_ne_zero,by simpa using row_eigen hw huh hj⟩
  have h₁ := h.stripe_bottom
  rw [he] at h₁
  have h₂ := h₁.unique (((row_bottom hw hn).pow r).C_mul hp)
  rw [Nat.cast_mul,mul_neg,neg_inj] at h₂
  have h₀ : (row T).rootMultiplicity 0 = M := by
    rw [row_order_zero]
    exact_mod_cast (mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.degrees.left_pos.ne' : (r:ℤ) ≠ 0) h₂).symm
  have hg : Gaps 1 (row T) := fun _ _ _ _ h => h
  have hm := hg.mass ht ha
  rw [hdeg,h₀,one_mul] at hm
  rw [slice,he,map_mul,map_pow,row_C,Polynomial.rootMultiplicity_mul
    (mul_ne_zero (Polynomial.C_ne_zero.mpr hp) (pow_ne_zero r ht)),
    Polynomial.rootMultiplicity_C,zero_add,order_pow ht]
  apply Nat.mul_lt_mul_of_pos_left _ h.degrees.left_pos
  by_contra! hle
  have hr := hc.no_resonance a
  rw [one_mul] at hr
  have hl := translateX_bottom a hw hn
  have hh : Centered (translateX a P) (translateX a Q) r s A B ((row T).rootMultiplicity a) := by
    refine ⟨w.translate a,by omega,?_,?_⟩
    · rw [stripe_translate (h.minimal.horizontal w.left).bound,he,map_mul,map_pow,
        show translateX a (C p) = C p from subst_C _ _ _,Nat.cast_mul,← mul_neg]
      exact (hl.pow r).C_mul hp
    · rw [stripe_translate (h.minimal.horizontal_right w.right).bound,hf,map_mul,map_pow,
        show translateX a (C q) = C q from subst_C _ _ _,Nat.cast_mul,← mul_neg]
      exact (hl.pow s).C_mul hq
  exact (hmin hh).not_ge hm

end J2
