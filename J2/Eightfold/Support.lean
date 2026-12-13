module

public import J2.Eightfold.Cap
public import J2.Residue.Directional
public import J2.NinetyNine.EightSupport

/-! # The box or two opposite roots on the half-slope face -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {f : Polynomial K} {J z : K}

structure Twin (P : Plane K) (z : K) : Prop where
  nz : z ≠ 0
  level : Level (dir 2 1) P 24
  order : (faceCol (dir 2 1) 24 P).rootMultiplicity z = 12
  sharp : Bound (inward 1 1) (center z (reindex (dir 2 1) 24 1 P)) (-12)

theorem zero_cap (hp : Level (dir 2 1) P 24)
    (hs : Bound (inward 1 1) (center 0 (reindex (dir 2 1) 24 1 P)) (-12)) :
    Bound (axis 0) P 6 := by
  rw [center,map_zero,add_zero,subst_id] at hs
  change Bound (dir 2 1) P 24 at hp
  intro d hd
  have ht := hp d hd
  rw [wt_dir] at ht
  let u := (24-2*(d 0:ℤ)-d 1).toNat
  have hm := hp.dir_entry (i := d 0) (j := d 1) (u := u) (by decide) (by unfold u; omega)
  unfold entry at hm
  rw [idx_eta] at hm
  have hh := hs _ (mem_support_iff.mpr (hm.trans_ne (mem_support_iff.mp hd)))
  rw [wt_inward,idx_left,idx_right] at hh
  rw [wt_axis]; unfold u at hh; omega

structure Box (P Q : Plane K) : Prop where
  left : Bound (axis 1) P 24
  right : Bound (axis 1) Q 36
  first : Bound (axis 0) P 6
  second : Bound (axis 0) Q 9
  lowP : Bound (inward 1 3) P (-16)
  lowQ : Bound (inward 1 3) Q (-24)
  diagonal : Level (dir 1 1) P 24

namespace Data
variable [CharZero K] [IsAlgClosed K] (h : Data P Q R f J)
include h

theorem half_cases (hp : Level (dir 2 1) P 24) :
    Bound (axis 0) P 6 ∨ ∃ z : K, Twin P z := by
  obtain ⟨z,k,hk,hz,ht,he⟩ := h.witness (by decide) (by decide) (by decide) hp
  rcases hk with rfl|rfl|rfl|rfl
  · norm_num at ht
  · have hh : Bound (inward 1 1) (center z (reindex (dir 2 1) 24 1 P)) (-12) :=
      he (by decide)
    by_cases h₀ : z = 0
    · exact .inl (zero_cap hp (h₀ ▸ hh))
    · exact .inr ⟨z,h₀,hp,hz,hh⟩
  · exact False.elim (h.no_eighteen (by decide) (by decide) (by decide) hp z hz)
  · have hpure : PureRow (dir 2 1) P 24 z :=
      full_multiplicity ((top_of_mem hp h.vertex (by simp [wt_idx])).faceCol_ne (by decide))
        (hp.faceCol_degree h.vertex (by decide) (by decide)) hz
    have hc : PureCorner (dir 2 1) P 0 24 z := by simpa [PureCorner,PureRow,wt_idx] using hpure
    have hm : MonoRow (dir 2 1) P 24 := by
      simpa [MonoCorner,MonoRow,wt_idx] using hc.trivial (by decide) (by decide) (by decide)
    exact .inl (h.cap (h.third hp hm))

theorem cap_after (hp : Level (dir 1 1) P 24) :
    ∃ U V R', Data U V R' f J ∧ Level (dir 1 1) U 24 ∧
      (Bound (axis 0) U 6 ∨ ∃ z : K, Twin U z) := by
  obtain ⟨z,k,hk,hz,ht,he⟩ := h.witness (by decide) (by decide) (by decide) hp
  obtain ⟨S,hs⟩ := h.shear (l := 1) (by decide) (by decide) z
  have hb := hp.subst (bound_x _ _) (bound_shiftY (n := 1) (w := dir 1 1) (by decide) z)
  refine ⟨_,_,S,hs,hb,?_⟩
  rcases hk with rfl|rfl|rfl|rfl
  · norm_num at ht
  · norm_num at ht
  · exact .inl (Bound.after_shear (b := 18) hp z (he (by decide)))
  · have hpure : PureRow (dir 1 1) P 24 z := full_multiplicity
      ((top_of_mem hp h.vertex (by simp [wt_idx])).faceCol_ne (by decide))
      (hp.faceCol_degree h.vertex (by decide) (by decide)) hz
    obtain ⟨hb',hm⟩ := hpure.translate hp (by decide) (n := 1) (by decide)
    exact hs.half_cases (hs.half hb' hm)

theorem alternatives : ∃ U V R', Data U V R' f J ∧ (Box U V ∨ ∃ z : K, Twin U z) := by
  obtain ⟨_,_,_,ht,hp⟩ := h.lower (by decide) (by decide) h.table.first
  obtain ⟨U,V,S,h',hd,hf⟩ := ht.cap_after hp
  refine ⟨U,V,S,h',hf.imp_left fun hf => ?_⟩
  have hg := h'.outer.1.right (by decide) (by decide) h'.vertex (by decide) hf h'.table.monic.bound
  have hlow := h'.eight.1
  exact ⟨h'.table.monic.bound,h'.table.second.axis_of_level (by decide),hf,hg,
    by simpa using hlow.first,by simpa using hlow.second,hd⟩

end Data
end J2.Eightfold
