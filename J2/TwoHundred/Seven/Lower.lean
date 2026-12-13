module

public import J2.TwoHundred.Seven.Column

/-! # Lowering the outer degree without translating by a negative power -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred.Seven.Column
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] {P Q R : Plane K} {J a z : K}
  {f : Polynomial K} {w : Weight} {l : ℕ}

variable (h : Column P Q R f a J)
include h

theorem missing : entry P 3 44 = 0 := by
  let d : Trace.Base K := ⟨P,45,by decide,h.table.monic⟩
  apply d.center_resonance (E := 15) (F := 20) (c := 3) h.equation h.jn rfl
  · intro i hi
    rw [slice_coeff]
    by_contra hn
    have hh := h.leftBound _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at hh
    omega
  · intro i hi
    rw [slice_coeff]
    by_contra hn
    have hh := h.rightBound _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at hh
    omega

theorem allowed (hl : 1 < l) (hp : PureRow (dir 1 l) P 45 z) : z = 0 ∨ 5 ≤ l := by
  rcases h.parityP.pure_shift hp (by decide) with hz|ho
  · exact .inl hz
  by_cases hz : z = 0
  · exact .inl hz
  right
  rw [Nat.ModEq] at ho
  by_contra! hlt
  have he : l = 3 := by omega
  subst l
  obtain ⟨α,hα,he⟩ := hp
  have hn := coeff_second_power hz (by decide : 0 < 45) hα
  rw [← he,faceCol] at hn
  obtain ⟨d,ht,hy⟩ := profile_hit (i := 1) hn
  obtain ⟨hd,hw⟩ := mem_face_iff.mp ht
  norm_num [wt_dir,hy] at hw
  have hx : d = idx 3 44 := exp_ext (by simp; omega) (by simp [hy])
  rw [hx] at hd
  exact MvPolynomial.mem_support_iff.mp hd h.missing

theorem shift (hl : 1 < l) (hu : l ≤ 7) (hp : PureRow (dir 1 l) P 45 z) :
    ∃ S, Column (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) S f a J := by
  have ht := h.parityP.pure_shift hp (by decide)
  have hy : Bound (inward 5 1) (shiftY l z) (inward 5 1 1) := by
    rcases h.allowed hl hp with rfl|hh
    · simpa [shiftY] using bound_y K (inward 5 1)
    exact bound_shiftY (by simp; omega) _
  exact ⟨_,h.shear (by omega) hu z,h.nz,h.origin,h.plus,h.minus,h.parityP.shift ht,
    h.parityQ.shift ht,h.leftBound.subst (bound_x _ _) hy,h.rightBound.subst (bound_x _ _) hy⟩

variable [IsAlgClosed K]

theorem no_split (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P 45) :
    ∃ z, PureRow w P 45 z :=
  h.sector.pure (F := 20) h.equation h.jn (by decide) hx hy hp

theorem lower_at (hl : 1 ≤ l) (hu : l ≤ 7) (hp : Level (dir 1 l) P 45) :
    ∃ U V S, Column U V S f a J ∧ Level (dir 1 1) U 45 ∧ Level (dir 1 1) V 60 := by
  induction l,hl using Nat.le_induction generalizing P Q R with
  | base => exact ⟨P,Q,R,h,hp,h.guide hp⟩
  | succ r hr ih =>
    obtain ⟨z,hz⟩ := h.no_split (by simp) (by simp; omega) hp
    obtain ⟨hb,hf⟩ := hz.translate hp (by simp) (n := r+1) (by simp)
    obtain ⟨_,h'⟩ := h.shift (by omega) hu hz
    refine ih h' (by omega) (advance hb hf (by decide) (by simp) rfl (by simp) ?_)
    intro u t h₁ h₂ h₃
    apply h'.no_split _ _ h₃
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      have hle : 1 ≤ (r:ℤ) := by omega
      nlinarith

theorem lower :
    ∃ U V S, Column U V S f a J ∧ Level (dir 1 1) U 45 ∧ Level (dir 1 1) V 60 :=
  h.lower_at (l := 7) (by decide) le_rfl h.table.first

end J2.TwoHundred.Seven.Column
