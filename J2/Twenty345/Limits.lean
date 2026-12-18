module

public import J2.Twenty345.P301K0
public import J2.Twenty345.P301K1
public import J2.Twenty345.P500K1
public import J2.Twenty345.P500K2
public import J2.Twenty345.P602K0
public import J2.Twenty345.P602K1
public import J2.Twenty345.P602K2

/-! # Degree restrictions for three separated profiles -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B : Polynomial A} [CharP (ResidueField A) 5]

namespace Patch

variable (h : Patch s x m u) (l : Law s x m B)
include h l

theorem six_separate (hs : Shape s m 6 0 2 0) (hu : IsUnit u) (hb : B.natDegree ≤ 2) :
    False := by
  obtain ⟨b,c,hc⟩ := h.separated l hu (by rw [hs.triples]; omega)
  obtain ⟨T,D,L,E,he⟩ := hc.tile hs (by decide) (by decide)
  have hd := (natDegree_map_le (p := B) (f := residue A)).trans hb
  rcases (show (B.map (residue A)).natDegree = 0 ∨ (B.map (residue A)).natDegree = 1 ∨
      (B.map (residue A)).natDegree = 2 by omega) with he'|he'|he' <;> rw [he'] at he
  · exact P602K0.impossible he
  · exact P602K1.impossible he
  exact P602K2.impossible he

theorem three_separate (hs : Shape s m 3 0 1 0) (hu : IsUnit u) (hb : B.natDegree ≤ 2) :
    (B.map (residue A)).natDegree = 2 := by
  obtain ⟨b,c,hc⟩ := h.separated l hu (by rw [hs.triples]; omega)
  obtain ⟨T,D,L,E,he⟩ := hc.tile hs (by decide) (by decide)
  have hd := (natDegree_map_le (p := B) (f := residue A)).trans hb
  by_contra hn
  rcases (show (B.map (residue A)).natDegree = 0 ∨ (B.map (residue A)).natDegree = 1
    by omega) with he'|he' <;> rw [he'] at he
  · exact P301K0.impossible he
  exact P301K1.impossible he

theorem five_separate (hs : Shape s m 5 0 0 0) (hu : IsUnit u) (hb : B.natDegree ≤ 2) :
    ConstantUnit B := by
  obtain ⟨b,c,hc⟩ := h.separated l hu (by rw [hs.triples]; omega)
  obtain ⟨T,D,L,E,he⟩ := hc.tile hs (by decide) (by decide)
  have hd := (natDegree_map_le (p := B) (f := residue A)).trans hb
  have hd' : (B.map (residue A)).natDegree = 0 := by
    by_contra hn
    rcases (show (B.map (residue A)).natDegree = 1 ∨ (B.map (residue A)).natDegree = 2
      by omega) with he'|he' <;> rw [he'] at he
    · exact P500K1.impossible he
    exact P500K2.impossible he
  have hg := eq_C_of_natDegree_eq_zero hd'
  exact ⟨_,fun e => l.primitive (by rw [hg,e,map_zero]),hg⟩

end Patch

end J2.Twenty345
