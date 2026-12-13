module

public import J2.NinetyNine.EightSupport
public import J2.Residue.Directional

/-! # Spacing of outer faces and the boundary of a sharp residue estimate -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Poles
open Residue

variable {K : Type*} [Field K] {P : Plane K} {m E p : ℕ} {w : Weight} {A : ℤ}

theorem separated (hw : 0 < w 1) (hx : p*w 1 < w 0) :
    Gaps (p+1) (faceCol w A P) := by
  intro i j hi hj hij
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hd).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_pair,he] at h₁
  rw [wt_pair,ht'] at h₂
  have h₃ : (t 0:ℤ) < d 0 := lt_of_mul_lt_mul_right
    (by have := mul_lt_mul_of_pos_right (Int.ofNat_lt.mpr hij) hw; omega)
    (le_trans (mul_nonneg (Int.natCast_nonneg _) hw.le) hx.le)
  have h₄ : (i:ℤ)+p < j := lt_of_mul_lt_mul_right (by
    linear_combination h₂.symm + h₁ + hx + mul_le_mul_of_nonneg_right
      (show (t 0:ℤ)+1 ≤ d 0 by omega)
      (le_trans (mul_nonneg (Int.natCast_nonneg _) hw.le) hx.le)) hw.le
  omega

theorem between (hw : 0 < w 1) (hx : p*w 1 < w 0) (hu : w 0 < (p+1)*w 1)
    (hp : 1 ≤ p) : Gaps (p+2) (faceCol w A P) := by
  intro i j hi hj hij
  have h₀ := separated hw hx hi hj hij
  obtain ⟨d,hd,he⟩ := profile_hit (i := 1) hi
  obtain ⟨t,ht,ht'⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hd).2
  have h₂ := (mem_face_iff.mp ht).2
  rw [wt_pair,he] at h₁
  rw [wt_pair,ht'] at h₂
  have hpos : 0 < w 0 := lt_of_le_of_lt (by positivity) hx
  have h₃ : (t 0:ℤ)+1 < d 0 := lt_of_mul_lt_mul_right (by
    linear_combination h₁.symm + h₂ + hu + mul_le_mul_of_nonneg_right
      (show (i:ℤ)+(p+1) ≤ j by omega) hw.le) hpos.le
  have h₄ : (i:ℤ)+2*p < j := lt_of_mul_lt_mul_right (by
    linear_combination h₂.symm + h₁ + 2*hx + mul_le_mul_of_nonneg_right
      (show (t 0:ℤ)+2 ≤ d 0 by omega) hpos.le) hw.le
  omega

theorem sharp_zero (hp : Level (dir p 1) P m) (hn : 0 < p) {k : ℕ}
    (he : (m:ℤ)-k = ↑E*p)
    (hs : Bound (inward 1 1) (center 0 (reindex (dir p 1) m 1 P)) (-(k:ℤ))) :
    Bound (axis 0) P E := by
  rw [center,map_zero,add_zero,subst_id] at hs
  unfold Level at hp
  rw [dir_one,mul_one] at hp
  intro d hd
  have ht := hp d hd
  rw [wt_dir] at ht
  let u := ((m:ℤ)-d 0*p-d 1).toNat
  have hm := hp.dir_entry (i := d 0) (j := d 1) (u := u) (by omega) (by unfold u; omega)
  unfold entry at hm
  rw [idx_eta] at hm
  have hh := hs _ (mem_support_iff.mpr (hm.trans_ne (mem_support_iff.mp hd)))
  rw [wt_inward,idx_left,idx_right] at hh
  rw [wt_axis]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : 0 < (p:ℤ))
  unfold u at hh
  omega

end J2.Poles
