module

public import J2.TwoFiftyFive.Triple.Counts
public import J2.ClockReduction.Positive

/-! # The multiplicity profiles that survive the positive-weight condition -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Triple
open Polynomial IsLocalRing ClockReduction

open scoped Classical

variable {ι : Type*} {s t r : Finset ι} {m : ι → ℕ}

theorem sub_total (h : Distribution s m) (ht : t ⊆ s) (hr : r ⊆ s \ t) :
    r.card + t.card ≤ 12 ∧ (∑ i ∈ r, m i) + (∑ i ∈ t, m i) ≤ 15 := by
  rw [← h.count,← h.total,← Finset.sum_sdiff ht]
  have := Finset.card_le_card hr
  rw [Finset.card_sdiff_of_subset ht] at this
  have := Finset.card_le_card ht
  exact ⟨by omega,Nat.add_le_add_right (Finset.sum_le_sum_of_subset hr) _⟩

/-- When at least two triple nodes lie outside a positive five-point
class, they must lie together with five nodes of multiplicity zero. -/
theorem Distribution.outside_five (h : Distribution s m)
    (ht : t ⊆ s) (hc : t.card = 5) (he : ∑ i ∈ t, m i = 9)
    (hn : num t m 3 + 2 ≤ num s m 3)
    (hr : r ⊆ s \ t) (hp : 0 < num r m 3) (hd : (11:ℤ) ∣ ∑ i ∈ r, sign m i) :
    r.card = 7 ∧ num r m 3 = 2 ∧ ∑ i ∈ r, m i = 6 := by
  have hu := sub_total h ht hr
  have ho := sub_total h ht (Finset.Subset.refl (s \ t))
  have hv (k) := num_sub m hr k
  have hi (k) := num_sdiff m ht k
  obtain ⟨_,hb⟩ := counts (s := s \ t) (fun i hi => h.upper i (Finset.mem_sdiff.mp hi).1)
  have h₁ := hv 1
  have h₂ := hv 2
  have h₃ := hi 3
  have hz : num r m 1 = 0 ∧ num r m 2 = 0 := by omega
  have hx := (counts (s := r) (fun i hi => h.upper i (Finset.mem_sdiff.mp (hr hi)).1)).2
  rw [sum_signed] at hd
  have ht : num r m 3 = 1 ∨ num r m 3 = 2 := by omega
  rcases ht with ht|ht <;> omega

theorem Distribution.five_bounds (h : Distribution s m)
    (ht : t ⊆ s) (hc : t.card = 5) (he : ∑ i ∈ t, m i = 9) :
    1 ≤ num t m 3 ∧ num t m 3 ≤ 3 := by
  have hh := counts (s := t) (fun i hi => h.upper i (ht hi))
  have := (num_sub m ht 2).trans h.bounds.2.1
  omega

/-- The local tests are indexed by the counts of triple roots, double
roots, simple roots and additional roots of the clock, in that order. -/
structure Shape (s : Finset ι) (m : ι → ℕ) (n d l g : ℕ) : Prop where
  upper : ∀ i ∈ s, m i ≤ 3
  triples : num s m 3 = n
  doubles : num s m 2 = d
  singles : num s m 1 = l
  extra : num s m 0 = g

def Cases (t : Finset ι) (m : ι → ℕ) (fixed : Prop) : Prop :=
  Shape t m 3 0 0 2 ∨ Shape t m 4 0 1 1 ∨ Shape t m 4 1 0 4 ∨ Shape t m 4 0 2 3 ∨
  fixed ∧ (Shape t m 2 0 3 0 ∨ Shape t m 2 1 1 1 ∨ Shape t m 3 1 2 0 ∨ Shape t m 3 2 0 1 ∨
    Shape t m 3 0 5 1 ∨ Shape t m 3 1 3 2 ∨ Shape t m 3 2 1 3)

theorem Distribution.shapes (h : Distribution s m)
    (ht : t ⊆ s) (hl : t.card < 12)
    (hp : 0 < ∑ i ∈ t, sign m i) (hd : (11:ℤ) ∣ ∑ i ∈ t, sign m i)
    (h₅ : t.card = 5 → (∑ i ∈ t, m i) = 9 → num s m 3 ≤ num t m 3 + 1) :
    2 ≤ num t m 3 ∧ Cases t m (num s m 3 = 3) := by
  have hu := h.positive_size ht hl hp hd
  have hg := (fun i hi => h.upper i (ht hi))
  obtain ⟨hc,hb⟩ := counts hg
  have h₀ := num_sdiff m ht 3
  have h₁ := h.triple
  have h₂ := h.bounds
  have h₃ := num_sub m ht 2
  have h₄ := sub_total h ht (Finset.Subset.refl (s \ t))
  have h₆ := (counts (s := s \ t) (fun i hi => h.upper i (Finset.mem_sdiff.mp hi).1)).2
  have hh (n d l g : ℕ) : Shape t m n d l g ↔
      num t m 3 = n ∧ num t m 2 = d ∧ num t m 1 = l ∧ num t m 0 = g :=
    ⟨fun h => ⟨h.triples,h.doubles,h.singles,h.extra⟩,
      fun h => ⟨hg,h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  rcases hu with ⟨h',he⟩|⟨h',he⟩|⟨h',he⟩
  · have := h₅ h' he
    refine ⟨by omega,?_⟩
    by_cases hn : num t m 3 = 3
    · exact .inl ((hh ..).mpr (by omega))
    refine .inr (.inr (.inr (.inr ⟨by omega,?_⟩)))
    by_cases h : num t m 2 = 0
    · exact .inl ((hh ..).mpr (by omega))
    exact .inr (.inl ((hh ..).mpr (by omega)))
  · refine ⟨by omega,?_⟩
    by_cases hn : num t m 3 = 4
    · exact .inr (.inl ((hh ..).mpr (by omega)))
    refine .inr (.inr (.inr (.inr ⟨by omega,.inr (.inr ?_)⟩)))
    by_cases h : num t m 2 = 1
    · exact .inl ((hh ..).mpr (by omega))
    exact .inr (.inl ((hh ..).mpr (by omega)))
  · refine ⟨by omega,?_⟩
    by_cases hn : num t m 3 = 4
    · by_cases h : num t m 2 = 1
      · exact .inr (.inr (.inl ((hh ..).mpr (by omega))))
      exact .inr (.inr (.inr (.inl ((hh ..).mpr (by omega)))))
    refine .inr (.inr (.inr (.inr ⟨by omega,.inr (.inr (.inr (.inr ?_)))⟩)))
    by_cases h : num t m 2 = 0
    · exact .inl ((hh ..).mpr (by omega))
    by_cases e : num t m 2 = 1
    · exact .inr (.inl ((hh ..).mpr (by omega)))
    exact .inr (.inr ((hh ..).mpr (by omega)))

end J2.TwoFiftyFive.Triple
