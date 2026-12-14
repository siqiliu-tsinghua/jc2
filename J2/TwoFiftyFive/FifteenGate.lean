module

public import J2.TwoFiftyFive.Fifteen
public import J2.Poles.DoubleMoments
public import J2.Cover.Full
public import J2.Cover.Masses

/-! # Both fifteen-degree tracks require a column with three or more triple roots -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive
open Polynomial Residue Poles Opposite

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H : Plane K} {f : Polynomial K} {z J : K} {k : ℕ}

/-- The only remaining root distributions have at least three triple roots. -/
structure TripleColumn (f : Polynomial K) : Prop where
  monic : f.Monic
  degree : f.natDegree = 15
  zero : f.rootMultiplicity 0 = 1
  upper : ∀ t, f.rootMultiplicity t ≤ 3
  clock : ∃ S, Clock 4 5 f S 1
  law : PowerMoments f 3 7 2
  lower : 3 ≤ (group f 3).card

theorem fifteen_gate (g : Fifteen P Q R f J) (hs : TripleFourSide P 30 10)
    (hz : f.rootMultiplicity 0 = 1) (ht : ∀ t, f.rootMultiplicity t ≤ 3)
    (ha : ∃ t, 2 ≤ f.rootMultiplicity t) : TripleColumn f := by
  have hl := fifteen_three g hs ht
  refine ⟨g.monic,g.degree,hz,ht,g.clock,hl,hl.count (by decide) ?_⟩
  by_contra hn
  have h₂ (t : K) : f.rootMultiplicity t ≤ 2 := by
    have := ht t
    by_contra! hh
    exact hn ⟨t,(mem_group (by decide : 0 < 3)).mpr (by omega)⟩
  obtain ⟨t,hu⟩ := ha
  obtain ⟨S,hc⟩ := g.clock
  exact (fifteen_two g hs h₂).no_doubles g.monic hc (by decide)
    (by rw [g.degree]; decide) hz h₂ ⟨t,(mem_group (by decide : 0 < 2)).mpr
      (le_antisymm (h₂ t) hu)⟩

theorem fifteen_column (g : Branch P Q H z 85 2 3 70 15 5 1 5 4 k)
    (hk : k = 2 ∨ k = 3) : TripleColumn (GD.unitLeading (col H)) := by
  obtain ⟨U,V,R,J,h,_,_⟩ := Cover.full g (γ := 6) rfl rfl
  obtain ⟨L,κ,hp,hz⟩ := g.positions
  have hc := g.corners hp hz
  have hm : ∀ q ∈ (Sieve.Edge.mk 70 15 5 1 5 4 k).corners 2 3,
      q.2.sum = 14 ∧ ∀ i ∈ q.2, i ≤ 3 := by
    rcases hk with rfl|rfl <;> decide +kernel
  obtain ⟨hs,ht⟩ := hm _ hc
  have hd : L.natDegree = 14 := (masses_total L).symm.trans hs
  have ho := g.column_positions hp
  rw [hd] at ho
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := ho.order_zero
  obtain ⟨U',V',R',h'⟩ := h.four_level (by decide) (.inr rfl) (by decide)
    (z := 0) (by omega) (by omega)
  obtain ⟨U'',V'',R'',h'',hl⟩ := h'.triple_four_side (by decide) rfl
    (z := 0) (by omega) (by omega)
  apply fifteen_gate h'' hl h₀
  · intro a
    by_cases ha : a = 0
    · rw [ha,h₀]; decide
    rw [ho.order ha,pow_one]
    by_cases hn : L.rootMultiplicity a = 0
    · omega
    exact ht _ ((masses_mem L).mpr ⟨a,(GD.root_mem ho.ne).mpr (by omega),rfl⟩)
  refine ⟨z^5,?_⟩
  rw [ho.order (pow_ne_zero _ g.root_ne),pow_one,hz]
  omega

end J2.TwoFiftyFive
