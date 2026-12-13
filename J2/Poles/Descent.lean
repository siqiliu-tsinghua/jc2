module

public import J2.Poles.Diagonal

/-! # Normalizing a monic row down to slope one using a surviving residue -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Poles.OuterWitness
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P : Plane K}
  {m E γ l : ℕ} {w : Weight}

omit [CharZero K] [IsAlgClosed K] in
theorem above (h : OuterWitness P m E γ) (he : E < m) (hd : E ∣ m)
    (hx : 0 < w 0) (hy : w 0 < w 1) (hu : w 1 ≤ γ*w 0) (hp : Level w P m) :
    ∃ z : K, PureRow w P m z := by
  have h₁ : 0 < w 1 := by omega
  have h₂ : w 0 * (E:ℤ) < m*w 1 := by
    rw [mul_comm (w 0)]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by omega) hy hx.le (by omega)
  obtain ⟨z,k,_,hk,hdv,hz,ht,_⟩ := h.witness hx h₁ h₂ hu hp
  have heq : k = m := by
    by_contra hh
    have hle := Nat.le_of_dvd (show 0 < m-k by omega) (Nat.dvd_sub hd hdv)
    have hlt : (m:ℤ) < k+E := by
      apply lt_of_mul_lt_mul_right _ h₁.le
      have : 0 < (E:ℤ) := Nat.cast_pos.mpr h.ep
      linear_combination ht + (E:ℤ)*hy
    omega
  exact ⟨z,full_multiplicity ((top_of_mem hp h.vertex (by simp [wt_idx])).faceCol_ne hx.ne')
    (hp.faceCol_degree h.vertex hx h₁) (hz.trans heq)⟩

omit [IsAlgClosed K] in
theorem lower (he : E < m) (hd : E ∣ m) (A : Plane K → Prop)
    (data : ∀ ⦃U⦄, A U → OuterWitness U m E γ)
    (step : ∀ ⦃U l⦄ (z : K), A U → 0 < l → l ≤ γ → A (subst (x K) (shiftY l z) U))
    (base : A P) (hl : 1 ≤ l) (hu : l ≤ γ) (hp : Level (dir 1 l) P m) :
    ∃ U, A U ∧ Level (dir 1 1) U m := by
  induction l,hl using Nat.le_induction generalizing P with
  | base =>
    exact ⟨P,base,by simpa using hp⟩
  | succ r hr ih =>
    obtain ⟨z,hz⟩ := (data base).above he hd (by simp) (by rw [dir_zero,dir_one]; omega)
      (by rw [dir_zero,dir_one,mul_one]; omega) hp
    obtain ⟨hb,hf⟩ := hz.translate hp (by simp) (n := r+1) (by simp)
    have hs := step z base (by omega) hu
    refine ih hs (by omega) (advance hb hf (by omega) (by simp) rfl (by simp) ?_)
    intro u t hu' ht h₁
    have hr' : (1:ℤ) ≤ r := by omega
    have hγ : (r:ℤ)+1 ≤ γ := by omega
    apply (data hs).above he hd _ _ _ h₁
    · simp [blend]; omega
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith
    · simp only [blend,dir_zero,dir_one,Nat.cast_add,Nat.cast_one]
      nlinarith

omit [IsAlgClosed K] in
theorem descend (he : E < m) (hd : E ∣ m) (A : Plane K → Prop)
    (data : ∀ ⦃U⦄, A U → OuterWitness U m E γ)
    (step : ∀ ⦃U l⦄ (z : K), A U → 0 < l → l ≤ γ → A (subst (x K) (shiftY l z) U))
    (last : ∀ ⦃U⦄, A U → Level (dir 1 1) U m → MonoRow (dir 1 1) U m → Bound (axis 0) U E)
    (base : A P) (hl : 1 ≤ l) (hu : l ≤ γ) (hp : Level (dir 1 l) P m) :
    ∃ U, A U ∧ Bound (axis 0) U E := by
  obtain ⟨P,base,hp⟩ := lower he hd A data step base hl hu hp
  have hu : 1 ≤ γ := hl.trans hu
  have h := data base
  have hv : Level (dir 1 1) P m := by simpa using hp
  obtain ⟨z,k,_,hk,hdv,hz,ht,hsharp⟩ := h.witness (by decide) (by decide)
    (by simp; omega) (by rw [dir_zero,dir_one,mul_one]; omega) hv
  have hs := step z base (Nat.zero_lt_one) hu
  refine ⟨_,hs,?_⟩
  simp only [dir_zero,dir_one,mul_one,one_mul] at ht hsharp
  rcases hk.eq_or_lt with hkm|hkm
  · have hpure : PureRow (dir 1 1) P m z := full_multiplicity
      ((top_of_mem hv h.vertex (by simp [wt_idx])).faceCol_ne (by decide))
      (hv.faceCol_degree h.vertex (by decide) (by decide)) (hz.trans hkm)
    obtain ⟨hb,hv'⟩ := hpure.translate hv (by decide) (n := 1) (by decide)
    exact last hs hb hv'
  · have := Nat.le_of_dvd (show 0 < m-k by omega) (Nat.dvd_sub hd hdv)
    exact (Bound.after_shear (b := ↑k) (show Bound (dir 1 1) P m by
      simpa [Level] using hv) z (hsharp (by omega))).mono (by omega)

end J2.Poles.OuterWitness
