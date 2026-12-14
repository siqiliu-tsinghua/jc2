module

public import J2.Poles.ResidueCap
public import J2.Cover.Full
public import J2.Local.Grid

/-! # Cyclic congruences along pure exterior shears -/

@[expose] public section
noncomputable section
namespace J2.DoubleTests
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {J z v : K}
    {m n r s D B c γ N i j a b l E F L H : ℕ}
    {d A u τ M g k : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem mixed_grid (hp : Bound (mixed u d) P E) (ha : d ∣ u+A) (a : K) :
    Grid (MvPolynomial.C a*reindex (mixed u d) E 1 P) A d E := by
  intro e he
  rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_C_mul] at he
  obtain ⟨l,hl,rfl⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul he))
  have ht := hp _ hl
  rw [idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr ht),wt_mixed]
  obtain ⟨b,hb⟩ := ha
  have hh : (u:ℤ)+A = d*(b:ℤ) := by exact_mod_cast hb
  exact ⟨(l 0:ℤ)-b*(l 1:ℤ),by linear_combination -(l 1:ℤ)*hh⟩

omit [IsAlgClosed K] in
theorem on_grid (h : Branch P Q G z g r s M B u d D c k) (hγ : γ = u+d)
    (he : D+d*g = B*γ) (ha : d ∣ u+A) :
    ∃ U V R : Plane K, ∃ J : K, Data r s D c B γ U V R (GD.unitLeading (col G)) J ∧
      Grid U A d ↑(r*D:ℕ) ∧ Grid V A d ↑(s*D:ℕ) := by
  obtain ⟨b,b',_,_,ht⟩ := Cover.full_coordinates h hγ he
  exact ⟨_,_,_,_,ht,mixed_grid h.leading_left.bound ha b,
    mixed_grid h.leading_right.bound ha b'⟩

omit [IsAlgClosed K] in
theorem shift_grid (hp : Grid P A d E) (hv : idx 0 m ∈ P.support)
    (h : PureRow (dir 1 l) P m z) (hm : 0 < m) (hq : Grid Q A d F) :
    Grid (subst (x K) (shiftY l z) Q) A d F := by
  by_cases hz : z = 0
  · simpa [hz,shiftY] using hq
  obtain ⟨a,ha,he⟩ := h
  have hn := coeff_second_power hz hm ha
  rw [← he,faceCol] at hn
  obtain ⟨e,ht,hy⟩ := profile_hit (i := 1) hn
  obtain ⟨hd,hw⟩ := mem_face_iff.mp ht
  rw [wt_dir,dir_one,hy,Nat.cast_sub hm,Nat.cast_one,mul_one,sub_mul,one_mul] at hw
  have hr := hp e hd
  rw [show e 0 = l by omega,hy,Nat.cast_sub hm,Nat.cast_one] at hr
  have h₀ := hp _ hv
  rw [idx_left,idx_right,Nat.cast_zero] at h₀
  apply hq.shift _ z
  rw [← Int.natCast_dvd_natCast,Nat.cast_add]
  convert dvd_sub hr h₀ using 1
  ring

/-- A pure row at every slope above τ allows integral shears all the
way down to τ. The support grid survives along the way. -/
theorem descend (h : Data r s D c B γ P Q R f J) (hc : 0 < c)
    (hd : D.Coprime c) (hl : D < B) (hz : 0 < f.rootMultiplicity z)
    (hu : f.rootMultiplicity z < B) (ht : 0 < τ) (hγ : τ ≤ γ)
    (hs : Grid P A d ↑(r*D:ℕ)) (hs' : Grid Q A d ↑(s*D:ℕ))
    (pure : ∀ {U V W : Plane K} {w : Weight}, Data r s D c B γ U V W f J →
      Grid U A d ↑(r*D:ℕ) → 0 < w 0 → τ*w 0 < w 1 → Level w U (r*B) →
        ∃ a : K, PureRow w U (r*B) a) :
    ∃ U V W, Data r s D c B τ U V W f J ∧ Grid U A d ↑(r*D:ℕ) ∧ Grid V A d ↑(s*D:ℕ) := by
  have hr : 0 < r := Nat.lt_trans (by decide) h.left
  have hm := Nat.mul_pos hr (h.dp.trans hl)
  suffices aux : ∀ {U V W : Plane K} {l : ℕ}, τ ≤ l → l ≤ γ →
      Data r s D c B γ U V W f J → Grid U A d ↑(r*D:ℕ) → Grid V A d ↑(s*D:ℕ) →
      Level (dir 1 l) U (r*B) →
      ∃ U V W, Data r s D c B τ U V W f J ∧ Grid U A d ↑(r*D:ℕ) ∧ Grid V A d ↑(s*D:ℕ) from
    aux hγ le_rfl h hs hs' h.table.first
  intro U V W l hj
  induction l,hj using Nat.le_induction generalizing U V W with
  | base =>
    intro _ g hs hs' hp
    obtain ⟨guide,o⟩ := g.outer_orders hc hd hl hz hu
    have hq : Level (dir 1 τ) V (s*B) := by
      obtain ⟨a,ha⟩ := top_exists (dir 1 τ) (show V ≠ 0 from
        fun hh => (g.monic.pow s).ne_zero (by rw [← g.second,hh,map_zero]))
      have hw : (dir 1 τ) 0*↑(r*D:ℕ) < ↑(r*B:ℕ)*(dir 1 τ) 1 := by
        rw [dir_zero,one_mul,dir_one,← Nat.cast_mul]
        exact_mod_cast (Nat.mul_lt_mul_of_pos_left hl hr).trans_le (Nat.le_mul_of_pos_right _ ht)
      have he := guide (by simp [ht]) hw (top_of_mem hp o.vertex (by simp [wt_idx])) ha
      apply ha.bound.mono
      apply le_of_eq
      apply mul_left_cancel₀ (show (↑(r*D:ℕ):ℤ) ≠ 0 from Int.natCast_ne_zero.mpr o.ep.ne')
      push_cast at he ⊢
      linear_combination he
    obtain ⟨T,hT⟩ := Residue.table g.table.monic hm ht hp hq
    exact ⟨U,V,T,⟨g.left,g.right,g.coprime,g.dp,g.bound,g.monic,g.degree,g.clock,
      g.first,g.second,g.jn,g.equation,hT⟩,hs,hs'⟩
  | succ j hj ih =>
    intro hj' g hgrid hgrid' hp
    obtain ⟨a,ha⟩ := pure g hgrid (by simp) (by simp; omega) hp
    obtain ⟨hb,hf⟩ := ha.translate hp (by simp) (n := j+1) (by simp)
    have g' := g.shear (by omega) hj' a
    have h₀ := (g.outer_orders hc hd hl hz hu).2.vertex
    have hg' := shift_grid hgrid h₀ ha hm hgrid
    refine ih (by omega) g' hg' (shift_grid hgrid h₀ ha hm hgrid')
      (advance hb hf hm (by simp) rfl (by simp) ?_)
    intro u t hu' ht' hh
    apply pure g' hg' _ _ hh
    · simp [blend]; omega
    simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
    have : (τ:ℤ) ≤ j := by omega
    nlinarith

end J2.DoubleTests
