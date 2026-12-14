module

public import J2.TwoFiftyFive.Nine.Column

/-! # Descent to the diagonal at height five times the exterior degree -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine.Column
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] {P Q R : Plane K} {J a z : K}
  {f : Polynomial K} {w : Weight} {l : ℕ}

variable (h : Column P Q R f a J)
include h

theorem missing : entry P 3 49 = 0 := by
  let d : Trace.Base K := ⟨P,50,by decide,h.table.monic⟩
  apply d.center_resonance (E := 10) (F := 15) (c := 3) h.equation h.jn rfl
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

theorem allowed (hl : 1 < l) (hp : PureRow (dir 1 l) P 50 z) : z = 0 ∨ 5 ≤ l := by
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
  have hn := coeff_second_power hz (by decide : 0 < 50) hα
  rw [← he,faceCol] at hn
  obtain ⟨d,ht,hy⟩ := profile_hit (i := 1) hn
  obtain ⟨hd,hw⟩ := mem_face_iff.mp ht
  norm_num [wt_dir,hy] at hw
  have hx : d = idx 3 49 := exp_ext (by simp; omega) (by simp [hy])
  rw [hx] at hd
  exact MvPolynomial.mem_support_iff.mp hd h.missing

theorem shift (hl : 1 < l) (hu : l ≤ 7) (hp : PureRow (dir 1 l) P 50 z) :
    ∃ S, Column (subst (x K) (shiftY l z) P) (subst (x K) (shiftY l z) Q) S f a J := by
  have ht := h.parityP.pure_shift hp (by decide)
  have hy : Bound (inward 5 1) (shiftY l z) (inward 5 1 1) := by
    rcases h.allowed hl hp with rfl|hh
    · simpa [shiftY] using bound_y K (inward 5 1)
    exact bound_shiftY (by simp; omega) _
  exact ⟨_,h.shear (by omega) hu z,h.nz,h.origin,h.plus,h.minus,h.light,h.parityP.shift ht,
    h.parityQ.shift ht,h.leftBound.subst (bound_x _ _) hy,h.rightBound.subst (bound_x _ _) hy⟩

variable [IsAlgClosed K]

theorem no_split (hx : 0 < w 0) (hy : w 0 < w 1) (hp : Level w P 50) :
    ∃ z, PureRow w P 50 z := by
  have hd : w 0*(10:ℕ) < (50:ℕ)*w 1 := by omega
  have ht := top_of_mem hp h.vertex (by simp [wt_idx])
  have hf := ht.faceCol_ne hx.ne'
  have hdeg := hp.faceCol_degree h.vertex hx (hx.trans hy)
  by_contra hh
  obtain ⟨hu,z,hz,hdiv⟩ := outer_pole (E := 10) (F := 15) (c := 3) h.equation h.jn
    (by decide) h.vertex (by decide) (by decide) hx (hx.trans hy) hd hp hh
  let g := faceCol w ((50:ℕ)*w 1) P
  have h₁ (z : K) : 10 ∣ g.rootMultiplicity z :=
    h.sector.orders (hx.trans hy) hx.ne' hd ht z
  have hlt : g.rootMultiplicity z < 50 := lt_of_le_of_ne
    ((order_le_degree g z).trans_eq hdeg) (fun hz => hh ⟨z,full_multiplicity hf hdeg hz⟩)
  change 0 < g.rootMultiplicity z at hz
  change g.natDegree = 50 at hdeg
  change _ ∣ _ * (g.rootMultiplicity z : ℤ) at hdiv
  have h₂ := h₁ z
  have hu' : 0 < w 0*(3:ℕ)-w 1 := by omega
  have h₃ := Int.le_of_dvd (mul_pos hu' (Nat.cast_pos.mpr hz)) hdiv
  have h₄ := mul_le_mul_of_nonneg_left
    (show (g.rootMultiplicity z : ℤ) ≤ 40 by omega) hu'.le
  have h₅ : 20 < g.rootMultiplicity z := by
    by_contra! hn
    have := mul_le_mul_of_nonneg_left (show (g.rootMultiplicity z : ℤ) ≤ 20 by omega) hu'.le
    omega
  have hg : Gaps 3 g := no_half_gap (by
    rintro ⟨k,hk⟩
    have h₆ : 2 < k := lt_of_mul_lt_mul_left (by omega) hx.le
    have := mul_le_mul_of_nonneg_left (show 3 ≤ k by omega) hx.le
    omega)
  by_cases he : z = 0
  · rw [he] at hlt h₅ h₂
    obtain ⟨y,_,hy',h₇⟩ := hg.order_at_zero hf (hlt.trans_eq hdeg.symm)
    have := Nat.le_of_dvd hy' (h₁ y)
    omega
  have := hg.order_bound he
  omega

theorem lower_at (hl : 1 ≤ l) (hu : l ≤ 7) (hp : Level (dir 1 l) P 50) :
    ∃ U V S, Column U V S f a J ∧ Level (dir 1 1) U 50 ∧ Level (dir 1 1) V 75 := by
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
    ∃ U V S, Column U V S f a J ∧ Level (dir 1 1) U 50 ∧ Level (dir 1 1) V 75 :=
  h.lower_at (l := 7) (by decide) le_rfl h.table.first

end J2.TwoFiftyFive.Nine.Column
