module

public import J2.Twenty345.Pairs

/-! # Selecting the positive fibre at a second factor of five -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 5]

theorem Patch.deep_shape (h : Patch s x m u) (hc : s.card = 16)
    (he : ∑ i ∈ s, m i = 20) (hu : ¬ u ∣ 5) :
    ∃ z : ResidueField A, let t := fibre s (red x) z
      (t.card = 7 ∧ (∑ i ∈ t, m i) = 15) ∨ (t.card = 11 ∧ (∑ i ∈ t, m i) = 20) := by
  obtain ⟨z,_,hp⟩ := h.positive hc he
  refine ⟨z,?_⟩
  let t := fibre s (red x) z
  have hh : t.card < s.card := h.spread.small _
  have ht : t ⊆ s := fibre_sub _ _ _
  have hb := (Finset.sum_le_sum_of_subset (f := m) ht).trans he.le
  have hi : ∑ i ∈ t, m i ≤ t.card*3 := by
    simpa using Finset.sum_le_card_nsmul t m 3 (fun j hj => h.upper j (ht hj))
  have h₅ : 5 ∣ ∑ j ∈ t, m j := h.mass (fun e => hu e.dvd) rfl
  have h₂₅ : (25:ℤ) ∣ ∑ i ∈ t, sign m i := h.square hu rfl
  change 0 < ∑ i ∈ t, sign m i at hp
  rw [sum_signed] at h₂₅ hp
  change (t.card = 7 ∧ (∑ i ∈ t, m i) = 15) ∨ (t.card = 11 ∧ (∑ i ∈ t, m i) = 20)
  have hq : (∑ i ∈ t, m i) = 5 ∨ (∑ i ∈ t, m i) = 10 ∨
      (∑ i ∈ t, m i) = 15 ∨ (∑ i ∈ t, m i) = 20 := by omega
  rcases hq with hq|hq|hq|hq <;> omega

theorem Patch.eleven (p : Patch t y m v) (hc : t.card = 11)
    (hu : Associated u 25) (he : u = d^(t.card-1)*v) (hd : residue A d = 0) :
    v ∣ 5 := by
  by_contra hn
  have hv := (p.square_scale hn (.inl hc)).trans hu.symm
  obtain ⟨r,hr⟩ := hv.symm.dvd
  have hh : d^(t.card-1)*r = 1 := by
    apply mul_left_cancel₀ p.ne
    calc
      _ = d^(t.card-1)*(v*r) := by ring
      _ = _ := by rw [← mul_assoc,← he,← hr,mul_one]
  have ht := congrArg (residue A) hh
  rw [map_mul,map_pow,hd,zero_pow (by omega : t.card-1 ≠ 0),zero_mul,map_one] at ht
  exact zero_ne_one ht

theorem same_mass (ht : t ⊆ s) (he : (∑ i ∈ t, m i) = ∑ i ∈ s, m i)
    {k : ℕ} (hk : 0 < k) : num t m k = num s m k := by
  suffices fibre t m k = fibre s m k by rw [num,num,this]
  apply Finset.Subset.antisymm (fun i hi => mem_fibre.mpr ⟨ht (mem_fibre.mp hi).1,(mem_fibre.mp hi).2⟩)
  intro i hi
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  refine mem_fibre.mpr ⟨?_,hm⟩
  by_contra hn
  have hh := Finset.sum_sdiff ht (f := m)
  have hi' := Finset.single_le_sum (s := s \ t) (f := m) (fun _ _ => Nat.zero_le _)
    (Finset.mem_sdiff.mpr ⟨hi,hn⟩)
  omega

end J2.Twenty345
