module

public import J2.ThreeEightyFour.TriadInflate

/-! # The actual width-five bound of the small component -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

omit [CharZero K] [IsAlgClosed K] in
theorem mirror_mem (h : Bound (dir 1 (-2)) P 144) {t : Exponent} (ht : t ∈ P.support) :
    idx (144-wt (dir 1 (-2)) t).toNat (t 1) ∈
      (reindex (dir 1 (-2)) 144 1 P).support := by
  apply MvPolynomial.mem_support_iff.mpr
  rw [← entry,h.reindex_entry (i := t 0) (by
    have hh := h _ ht; rw [wt_dir] at hh ⊢; omega),entry,idx_eta]
  exact MvPolynomial.mem_support_iff.mp ht

omit [CharZero K] [IsAlgClosed K] in
theorem reverse_degree (h : Pair P Q b) (G : K[X]) :
    (border (mirror G 144 P)).natDegree = 48 := by
  have hb : Bound (axis 1) (mirror G 144 P) 48 :=
    (reindex_y _ h.hp).subst (bound_x _ _) (bound_moveY G)
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [← slice_border,hb.slice_zero (by omega),eval_zero]
  apply le_natDegree_of_ne_zero
  rw [← slice_border,mirror_top h.rp (j := 48) h.hp (n := 240) (by decide),
    ← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero,slice_coeff]
  exact MvPolynomial.mem_support_iff.mp h.mp

theorem Rows.width_of_face (h : Rows P b c f) (p : Pair P Q b)
    (hp : Bound (mixed 8 3) P 24) (hq : Bound (mixed 8 3) Q 32)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (s : Poles.Face 3 4 8 5 16 (MvPolynomial.C u*outer 24 P) (MvPolynomial.C v*outer 32 Q) g J)
    (hw : g.rootMultiplicity w = 5) :
    Bound (inward 3 1) (mirror (correction b f) 144 P) (-144) := by
  let G := correction b f
  have h₀ := (outer_top (n := 24) hp p.rp p.mp (by decide)).C_mul hu
  have h₁ := (outer_top (n := 32) hq p.rq p.mq (by decide)).C_mul hv
  have he : turn (liftV G) 456 (MvPolynomial.C u*outer 24 P) =
      MvPolynomial.C u*inflateX 3 (mirror G 144 P) := by
    rw [← inflate_mirror hp,turn,turn,reindex_C_mul,map_mul,subst_C]
    rfl
  have hs (d : Exponent) :
      d ∈ (turn (liftV G) 456 (MvPolynomial.C u*outer 24 P)).support ↔
      d ∈ (inflateX 3 (mirror G 144 P)).support := by
    rw [he,MvPolynomial.mem_support_iff,MvPolynomial.coeff_C_mul,MvPolynomial.mem_support_iff]
    simp [hu]
  have ht : Reverse (MvPolynomial.C u*outer 24 P) (MvPolynomial.C v*outer 32 Q)
      (liftV G) g J (-G.eval 0) w := by
    refine ⟨s,hw,h₀,h₁,liftV_border G,liftV_derivative G,?_,?_,?_⟩
    · rw [he,map_mul,border_C,inflate_border,natDegree_C_mul hu,reverse_degree p]
    · exact fun t ht => inflate_grid _ _ ((hs t).mp ht)
    · exact fun t ht => inflate_gap (h.error p.rp p.hp) t ((hs t).mp ht)
  intro d hd
  have hh := ht.steep _ ((hs _).mpr (inflateX_mem (by decide : 0 < 3) hd))
  rw [wt_inward,idx_left,idx_right] at hh
  rw [wt_inward]
  omega

theorem Rows.width (h : Rows P b c f) (p : Pair P Q b) :
    Bound (inward 3 1) (mirror (correction b f) 144 P) (-144) := by
  obtain ⟨H,z,hz⟩ := p.left
  obtain ⟨u,v,J,hu,hv,hf⟩ := Cover.face_coordinates hz
  obtain ⟨w,_,ho,_⟩ := Cover.orbit hz
  exact h.width_of_face p hz.leading_left.bound hz.leading_right.bound hu hv hf (ho w rfl)

theorem Rows.nonzero (h : Rows P b c f) (p : Pair P Q b) : f ≠ 0 := by
  intro hf
  have hp := h.width p
  simp [mirror,correction,hf,reflect_zero,moveY] at hp
  have ht : Bound (dir 1 (-5)) P 0 := by
    intro t h'
    have hu := p.rp _ h'
    have hv := hp _ (mirror_mem p.rp h')
    rw [wt_inward,idx_left,idx_right,wt_dir] at hv
    rw [wt_dir] at hu ⊢
    omega
  obtain ⟨H,z,hz⟩ := p.left
  exact absurd (hz.minimal.keller.axis_le hz.minimal.bad ht 0 (by decide)) (by decide)

end J2.ThreeEightyFour.Triad
