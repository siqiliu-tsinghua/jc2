module

public import J2.Twenty345.FiveUnit

/-! # A dense fibre of mass fifteen must have seven separated sites -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B E : Polynomial A} [CharP (ResidueField A) 5] {g : ℕ}

namespace Patch
variable (h : Patch s x m u) (l : Law s x m B)
include h l

theorem dense (hb : B.natDegree ≤ 1) (hu : u ∣ 5) (hn : ¬IsUnit u)
    (hm : (∑ i ∈ s, m i) ≤ 20) (h₃ : num s m 3 ≤ 5)
    (hs : (∑ i ∈ s, m i) < 5*num s m 3) :
    ∃ z, let t := fibre s (red x) z
         Shape t m 4 0 3 0 ∨ Shape t m 5 0 0 0 ∨ Five t m ∧ num t m 0 = 0 := by
  obtain ⟨z,hz⟩ := dense_fibre (w := red x) hs
  let t := fibre s (red x) z
  change (∑ i ∈ t, m i) < 5*num t m 3 at hz
  have ht : t ⊆ s := fibre_sub _ _ _
  have he : 5 ∣ (∑ i ∈ t, m i) := h.mass hn rfl
  have hl := (num_sub m ht 3).trans h₃
  have hk := (Finset.sum_le_sum_of_subset ht (f := m)).trans hm
  have ht' : ∀ i ∈ t, m i ≤ 3 := fun i hi => h.upper _ (ht hi)
  have hx := counts ht'
  have hc : 1 < t.card := by omega
  have hg := h.extra_alone hu (t := t) (z := z) rfl hc
  refine ⟨z,?_⟩
  change Shape t m 4 0 3 0 ∨ Shape t m 5 0 0 0 ∨ Five t m ∧ num t m 0 = 0
  by_cases ha : num t m 3 < 4
  · exact (h.no_three l hb hu (z := z) (t := t) rfl ⟨ht',by omega,by omega,by omega,hg⟩).elim
  by_cases hd : num t m 3 = 4
  · by_cases h₂ : num t m 2 = 0
    · exact .inl ⟨ht',hd,h₂,by omega,hg⟩
    have hc' : t.card = 6 := by omega
    obtain ⟨_,_,_,_,f,hv,p⟩ := h.down (t := t) (z := z) rfl hc
    exact (p.no_six_sites hc' (p.small_unit hc'.le
      (five_scale hu hv (by omega) f.small h.ne))).elim
  by_cases he' : (∑ i ∈ t, m i) = 20
  · exact .inr (.inr ⟨⟨by omega,he'⟩,hg⟩)
  exact .inr (.inl ⟨ht',by omega,by omega,by omega,hg⟩)

theorem four_unit (hb : B.natDegree ≤ 1) (hu : u ∣ 5) (hc : s.card = 7)
    (hm : (∑ i ∈ s, m i) = 15) (h₃ : num s m 3 = 4) : IsUnit u := by
  by_contra hn
  obtain ⟨z,hz⟩ := h.dense l hb hu hn (by omega) (by omega) (by omega)
  have ht := (num_sub m (fibre_sub s (red x) z) 3).trans h₃.le
  have hs := h.spread.small z
  rcases hz with hz|hz|hz
  · have := shape_card hz
    omega
  · rw [hz.triples] at ht; contradiction
  rw [hz.1.triples] at ht
  contradiction

theorem four_linear (hb : B.natDegree ≤ 1) (hs : Shape s m 4 0 3 0)
    (hu : IsUnit u) :
    (B.map (residue A)).natDegree = 1 ∧ ∀ i ∈ s, m i = 3 → IsUnit (B.eval (x i)) := by
  obtain ⟨_,_,p⟩ := h.separated l hu (by rw [hs.triples];omega)
  constructor
  · obtain ⟨_,_,_,_,hc⟩ := p.tile hs (by decide) (by decide)
    have hh := (natDegree_map_le (p := B) (f := residue A)).trans hb
    by_contra hn
    rw [show (B.map (residue A)).natDegree = 0 by omega] at hc
    exact P403K0.impossible hc
  intro i hi hm
  have he := p.eqn i hi hm
  rw [← residue_ne_zero_iff_isUnit,← eval_map_apply]
  intro hz
  apply p.constant
  rw [← he,show (B.map (residue A)).eval (red x i) = 0 from hz,zero_pow (by decide : 7 ≠ 0),
    zero_mul]

end Patch

end J2.Twenty345
