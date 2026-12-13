module

public import J2.TwoTen.Ten.Reverse

/-! # Simultaneous support inequalities for the change of variables at infinity -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open Polynomial Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {z J a : K}

abbrev move (a : K) := subst (x K) (shiftY 1 a)

structure Box (P : Plane K) (E r : ℕ) (δ : K) : Prop where
  degree : Bound (dir 1 1) P (↑(2*E:ℕ))
  side : Bound (axis 0) P E
  other : Bound (axis 0) (move δ P) E
  half : δ = 0 → Bound (dir 2 1) P (↑(2*E:ℕ))
  inner : Bound (inward 1 2) P (-↑(2*E-r:ℕ))

theorem half_box {E r : ℕ} (hp : Bound (dir 2 1) P (↑(2*E:ℕ)))
    (hi : Bound (inward 1 2) P (-↑(2*E-r:ℕ))) : Box P E r 0 := by
  have hs : Bound (axis 0) P E := by
    intro m hm
    have hh := hp m hm
    rw [wt_dir] at hh
    rw [wt_axis]; omega
  refine ⟨?_,hs,by simpa [move,shiftY] using hs,fun _ => hp,hi⟩
  intro m hm
  have hh := hp m hm
  rw [wt_dir] at hh ⊢
  omega

theorem moved {a' : ℤ} (hp : Bound (dir 1 1) P a') (t : K) : Bound (dir 1 1) (move t P) a' :=
  hp.subst (bound_x _ _) (bound_shiftY (by decide) t)

variable [CharZero K] [IsAlgClosed K]

theorem half_partner (g : Input P Q R z J) (hz : z ≠ 0)
    (hq : Level (dir 2 1) Q 60) : Bound (dir 2 1) P 36 := by
  have ht : Level (dir 74 38) Q 60 := by
    intro m hm
    have h₁ := hq m hm
    have h₂ := (monic_right g).bound m hm
    rw [wt_axis] at h₂
    norm_num [wt_dir] at h₁ ⊢
    omega
  have hn : P ≠ 0 := fun he => (g.monic.pow 3).ne_zero (by rw [← g.first,he,map_zero])
  obtain ⟨t,h⟩ := top_exists (dir 74 38) hn
  have he := (guide g hz).1 (by decide) (by decide)
    (top_of_mem ht (corner g) (by simp [wt_idx])) h
  intro m hm
  have hh := h.bound m hm
  norm_num [wt_dir] at hh he ⊢
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem mixed_after (hq : Level (dir 1 1) Q 60)
    (ha : (faceCol (dir 1 1) 60 Q).rootMultiplicity a = 30) :
    ¬ ∃ b : K, PureRow (dir 1 1) (move a Q) 60 b := by
  have hb : Bound (dir 1 1) Q 60 := hq
  have he : faceCol (dir 1 1) 60 (move a Q) = (faceCol (dir 1 1) 60 Q).comp (X+C a) := by
    rw [faceCol,← (moved hb a).border_reindex,move,reindex_shear (by decide),
      border_center,hb.border_reindex]
    rfl
  have hn : faceCol (dir 1 1) 60 Q ≠ 0 := by
    intro h₀
    rw [h₀,rootMultiplicity_zero] at ha
    omega
  have hm : (faceCol (dir 1 1) 60 (move a Q)).rootMultiplicity 0 = 30 := by
    rw [he,order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add,ha]
  rintro ⟨b,c,hc,hf⟩
  change faceCol (dir 1 1) 60 (move a Q) = _ at hf
  rw [hf,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc)
    (pow_ne_zero 60 (X_sub_C_ne_zero b))),rootMultiplicity_C,order_pow (X_sub_C_ne_zero b)] at hm
  omega

theorem support (g : Input P Q R z J) (hz : z ≠ 0) :
    ∃ U V W δ b, Input U V W z J ∧ Stage U V z b ∧ Box U 18 6 δ ∧ Box V 30 10 δ := by
  obtain ⟨U,V,W,s,hp,hq⟩ := diagonal g hz (l := 4) (by decide) (by decide) g.table.second
  by_cases hn : ∃ a : K, PureRow (dir 1 1) V 60 a
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨hb,hm⟩ := ha.translate hq (n := 1) (by decide) (by decide)
    have t := s.shear (l := 1) (by decide) (by decide) a
    obtain ⟨T,hT⟩ := test t hz (moved hp a) hb
    have ht := hT.half t hz hm
    obtain ⟨b,h⟩ := stage t hz
    exact ⟨_,_,_,0,b,t,h,half_box (half_partner t hz ht) h.tie.first,half_box ht h.tie.second⟩
  obtain ⟨T,hT⟩ := test s hz hp hq
  obtain ⟨a,_,ha,ha'⟩ := hT.mixed s hn
  have t := s.shear (l := 1) (by decide) (by decide) a
  obtain ⟨S,hS⟩ := test t hz (moved hp a) (moved hq a)
  obtain ⟨δ,hδ,_,hδ'⟩ := hS.mixed t (mixed_after hq ha)
  have l := t.shear (l := 1) (by decide) (by decide) δ
  obtain ⟨b,h⟩ := stage t hz
  exact ⟨_,_,_,δ,b,t,h,⟨moved hp a,
    (guide t hz).1.right (by decide) (by decide) (corner t) (by decide) ha' (monic_right t).bound,
    (guide l hz).1.right (by decide) (by decide) (corner l) (by decide) hδ' (monic_right l).bound,
    fun h => (hδ h).elim,h.tie.first⟩,
    ⟨moved hq a,ha',hδ',fun h => (hδ h).elim,h.tie.second⟩⟩

end J2.TwoTen.Ten
