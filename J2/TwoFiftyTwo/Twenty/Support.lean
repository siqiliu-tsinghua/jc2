module

public import J2.TwoFiftyTwo.Twenty.Reverse
public import J2.TwoTen.Ten.Support

/-! # Joint support after centering one or two quadratic branches -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Twenty
open Polynomial Residue
open TwoTen.Ten (Box move moved half_box)

variable {K : Type*} [Field K] {P Q R : Plane K} {z J a : K}

variable [CharZero K] [IsAlgClosed K]

theorem half_partner (g : Input P Q R z J) (hz : z ≠ 0)
    (hq : Level (dir 2 1) P 48) : Bound (dir 2 1) Q 72 := by
  have ht : Level (dir 146 74) P 48 := by
    intro m hm
    have h₁ := hq m hm
    have h₂ := (monic_left g).bound m hm
    rw [wt_axis] at h₂
    norm_num [wt_dir] at h₁ ⊢
    omega
  have hn : Q ≠ 0 := fun he => (g.monic.pow 3).ne_zero (by rw [← g.second,he,map_zero])
  obtain ⟨t,h⟩ := top_exists (dir 146 74) hn
  have he := (guide g hz).1 (by decide) (by decide)
    (top_of_mem ht (corner g) (by simp [wt_idx])) h
  intro m hm
  have hh := h.bound m hm
  norm_num [wt_dir] at hh he ⊢
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem mixed_after (hq : Level (dir 1 1) P 48)
    (ha : (faceCol (dir 1 1) 48 P).rootMultiplicity a = 24) :
    ¬ ∃ b : K, PureRow (dir 1 1) (move a P) 48 b := by
  have hb : Bound (dir 1 1) P 48 := hq
  have he : faceCol (dir 1 1) 48 (move a P) = (faceCol (dir 1 1) 48 P).comp (X+C a) := by
    rw [faceCol,← (moved hb a).border_reindex,move,reindex_shear (by decide),
      border_center,hb.border_reindex]
    rfl
  have hn : faceCol (dir 1 1) 48 P ≠ 0 := by
    intro h₀
    rw [h₀,rootMultiplicity_zero] at ha
    omega
  have hm : (faceCol (dir 1 1) 48 (move a P)).rootMultiplicity 0 = 24 := by
    rw [he,order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add,ha]
  rintro ⟨b,c,hc,hf⟩
  change faceCol (dir 1 1) 48 (move a P) = _ at hf
  rw [hf,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc)
    (pow_ne_zero 48 (X_sub_C_ne_zero b))),rootMultiplicity_C,order_pow (X_sub_C_ne_zero b)] at hm
  omega

theorem support (g : Input P Q R z J) (hz : z ≠ 0) :
    ∃ U V W δ b f, Input U V W z J ∧ Stage U V z b f ∧ Box U 24 8 δ ∧ Box V 36 12 δ := by
  obtain ⟨U,V,W,s,hp,hq⟩ := diagonal g hz (l := 4) (by decide) (by decide) g.table.first
  by_cases hn : ∃ a : K, PureRow (dir 1 1) U 48 a
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨hb,hm⟩ := ha.translate hp (n := 1) (by decide) (by decide)
    have t := s.shear (l := 1) (by decide) (by decide) a
    obtain ⟨T,hT⟩ := test t hz hb (moved hq a)
    have ht := hT.half t hz hm
    obtain ⟨b,f,h⟩ := stage_face t.toFace hz
    exact ⟨_,_,_,0,b,f,t,h,half_box ht h.tie.first,half_box (half_partner t hz ht) h.tie.second⟩
  obtain ⟨T,hT⟩ := test s hz hp hq
  obtain ⟨a,_,ha,ha'⟩ := hT.mixed s hn
  have t := s.shear (l := 1) (by decide) (by decide) a
  obtain ⟨S,hS⟩ := test t hz (moved hp a) (moved hq a)
  obtain ⟨δ,hδ,_,hδ'⟩ := hS.mixed t (mixed_after hp ha)
  have l := t.shear (l := 1) (by decide) (by decide) δ
  obtain ⟨b,f,h⟩ := stage_face t.toFace hz
  exact ⟨_,_,_,δ,b,f,t,h,⟨moved hp a,ha',hδ',fun h => (hδ h).elim,h.tie.first⟩,
    ⟨moved hq a,
    (guide t hz).1.right (by decide) (by decide) (corner t) (by decide) ha' (monic_left t).bound,
    (guide l hz).1.right (by decide) (by decide) (corner l) (by decide) hδ' (monic_left l).bound,
    fun h => (hδ h).elim,h.tie.second⟩⟩

end J2.TwoFiftyTwo.Twenty
