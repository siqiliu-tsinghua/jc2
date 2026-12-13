module

public import J2.NinetyNine.EightCap

/-! # The two simultaneous support inequalities in the eightfold branch -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {f : Polynomial K} {J : K}
  {w : Weight} {A B : ℤ} {l : ℕ}

theorem reindex_hom (hp : IsWeightedHomogeneous w P A) (B : ℤ) :
    reindex w B 1 P = x K^(B-A).toNat * subst 1 (y K) P := by
  rw [P.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [reindex_term,wt_eq_of_mem hp hd,monomial_pair,map_mul,map_mul,map_pow,map_pow,
    subst_C,subst_x,subst_y,one_pow,one_mul]
  ring

theorem reindex_shear (h : l*w 0 = w 1) (P : Plane K) (z : K) (B : ℤ) :
    reindex w B 1 (subst (x K) (shiftY l z) P) = center z (reindex w B 1 P) := by
  have hx := isWeightedHomogeneous_X K w 0
  have hy : IsWeightedHomogeneous w (shiftY l z) (w 1) := by
    have hh := (hx.pow l).C_mul z
    rw [nsmul_eq_mul,h] at hh
    exact (isWeightedHomogeneous_X K w 1).add hh
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hm := isWeightedHomogeneous_monomial w d (P.coeff d) rfl
  rw [reindex_hom (homogeneous_subst hm hx hy),reindex_term,monomial_pair]
  simp [shiftY,center,wt]
  ring

theorem Bound.after_shear {a b : ℤ} (h : Bound (dir 1 1) P a) (z : K)
    (he : Bound (inward 1 1) (center z (reindex (dir 1 1) a 1 P)) (-b)) :
    Bound (axis 0) (J2.subst (x K) (shiftY 1 z) P) (a-b) := by
  rw [← reindex_shear (l := 1) (by decide)] at he
  have hb := h.subst (bound_x _ _) (bound_shiftY (n := 1) (w := dir 1 1) (by decide) z)
  intro d hd
  have hh := hb _ hd
  rw [wt_dir] at hh
  let u := (a-((d 0:ℤ)+d 1)).toNat
  have hu : (d 0:ℤ)+u+d 1*1 = a := by unfold u; omega
  have hm := hb.reindex_entry hu
  unfold entry at hm
  rw [idx_eta] at hm
  have ht := he _ (mem_support_iff.mpr (hm.trans_ne (mem_support_iff.mp hd)))
  rw [wt_inward,idx_left,idx_right] at ht
  rw [wt_axis]; omega

namespace NinetyNine
variable [CharZero K] [IsAlgClosed K]

theorem Data.cap_after (h : Data 8 P Q R f J) (hp : Level (dir 1 1) P 18) :
    ∃ U V R', Data 8 U V R' f J ∧ Level (dir 1 1) U 18 ∧ Bound (axis 0) U 6 := by
  obtain ⟨z,k,hk,hz,ht,he⟩ := h.witness (by decide) (by decide) (by decide) hp
  obtain ⟨S,hs⟩ := h.shear (l := 1) (by decide) (by decide) z
  have hb := hp.subst (bound_x _ _) (bound_shiftY (n := 1) (w := dir 1 1) (by decide) z)
  refine ⟨_,_,S,hs,hb,?_⟩
  rcases hk with rfl|rfl|rfl
  · norm_num at ht
  · have hh := he (by decide)
    norm_num at hh
    exact Bound.after_shear (b := 12) hp z hh
  · have hpure : PureRow (dir 1 1) P 18 z := full_multiplicity
      ((top_of_mem hp h.vertex (by simp [wt_idx])).faceCol_ne (by decide))
      (hp.faceCol_degree h.vertex (by decide) (by decide)) hz
    obtain ⟨hb',hm⟩ := hpure.translate hp (by decide) (n := 1) (by decide)
    exact hs.cap (hs.half hb' hm)

structure Box (P Q : Plane K) : Prop where
  left : Bound (axis 1) P 18
  right : Bound (axis 1) Q 27
  first : Bound (axis 0) P 6
  second : Bound (axis 0) Q 9
  lowP : Bound (inward 1 3) P (-16)
  lowQ : Bound (inward 1 3) Q (-24)

theorem Data.support (h : Data 8 P Q R f J) :
    ∃ U V R', Data 8 U V R' f J ∧ Box U V := by
  obtain ⟨_,_,_,ht,hp⟩ := h.lower (by decide) (by decide) h.table.first
  obtain ⟨U,V,S,h',_,hf⟩ := ht.cap_after hp
  have hg := h'.outer.1.right (by decide) (by decide) h'.vertex (by decide) hf h'.table.monic.bound
  have hlow := h'.cluster.eight.1
  exact ⟨U,V,S,h',h'.table.monic.bound,h'.table.second.axis_of_level (by decide),hf,hg,by simpa using hlow.first,
    by simpa using hlow.second⟩

end NinetyNine

end J2
