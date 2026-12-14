module

public import J2.ClockReduction.Resolve

/-! # Existence of a residue class with positive total signed weight -/

@[expose] public section
noncomputable section
namespace J2.ClockReduction
open Polynomial IsLocalRing

open scoped Classical

variable {K ι : Type*} [Field K] {s : Finset ι} {w : ι → ℤ} {p : ℕ}
    {A : ValuationSubring K} {x : ι → A} {c : A}

theorem Signed.total {u : K} {y : ι → K} (h : Signed s y w u (C 1))
    (hu : u ≠ 0) (hs : 1 < s.card) [CharZero K] : ∑ i ∈ s, w i = 0 := by
  have he := h.sum (h.injective hu one_ne_zero) (by rw [natDegree_C]; omega)
  rw [coeff_C,ite_eq_right (by omega),mul_zero] at he
  exact_mod_cast he

theorem positive_fibre {α : Type*} {z : ι → α} (ht : ∑ i ∈ s, w i = 0)
    (h : ∃ a ∈ s.image z, ∑ i ∈ fibre s z a, w i ≠ 0) :
    ∃ a ∈ s.image z, 0 < ∑ i ∈ fibre s z a, w i := by
  obtain ⟨a,ha,hn⟩ := h
  have he : ∑ a ∈ s.image z, ∑ i ∈ fibre s z a, w i = 0 :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem z hi) w).trans ht
  by_contra! hh
  rw [← Finset.add_sum_erase _ _ ha] at he
  have h₀ := Finset.sum_nonpos (s := (s.image z).erase a) (f := fun b => ∑ i ∈ fibre s z b, w i)
    (fun b hb => hh b (Finset.mem_of_mem_erase hb))
  have := hh a ha
  omega

variable [CharP (ResidueField A) p] [Fact p.Prime]

theorem Configuration.positive (h : Configuration s x w c p) (ht : ∑ i ∈ s, w i = 0) :
    ∃ a ∈ s.image (red x), 0 < ∑ i ∈ fibre s (red x) a, w i := by
  obtain ⟨a,ha,d,hd,he⟩ := h.signed.unit h.distinct
    (by rw [Polynomial.map_C,map_one]) one_ne_zero h.spread h.count.le
  refine positive_fibre ht ⟨a,ha,fun hz => ?_⟩
  rw [hz,Int.cast_zero] at he
  exact mul_ne_zero h.ne hd.ne_zero he.symm

theorem Configuration.large (h : Configuration s x w c p)
    (hw : ∀ i ∈ s, w i ≠ 0) {a : ResidueField A} (ha : a ∈ s.image (red x)) :
    1 < (fibre s (red x) a).card := by
  have ht := h.dvd ha
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp ha
  have hm : i ∈ fibre s (red x) a := mem_fibre.mpr ⟨hi,he⟩
  by_contra! hh
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp
    (le_antisymm hh (Finset.card_pos.mpr ⟨i,hm⟩))
  rw [hj,Finset.mem_singleton] at hm
  rw [hj,← hm,Finset.sum_singleton] at ht
  have hv := Int.natAbs_dvd_natAbs.mpr ht
  rw [Int.natAbs_natCast] at hv
  exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (hw i hi)))
    (h.bound i hi) hv

end J2.ClockReduction
