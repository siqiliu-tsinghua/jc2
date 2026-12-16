module

public import J2.Fifteen37.Contract

/-! # All reduced shapes, including collisions and dropped degrees -/

@[expose] public section
noncomputable section
namespace J2.Fifteen37
open Polynomial Good

variable {K : Type*} [Field K] {f g l u : K[X]} {a b t J : K}
    {i j k n : ℕ}
local notation "L" => Good.linear

inductive Shape : K[X] → K[X] → Prop where
  | negative {a : K} : a ≠ 0 → Shape (L a) (L a^20)
  | positive {a b : K} : a ≠ 0 → (L a^23*L b^32).coeff 37 = b^37 →
      Shape (L a^13*L b^2) (L a*L b^3)
  | mixed {a b : K} : a ≠ 0 → b ≠ 0 → (L a^23*L b^16).coeff 37 = 0 →
      Shape (L a^13*L b) (L a*L b^20)

namespace Special
variable [CharP K 37] [IsAlgClosed K] (h : Special f g l)
include h

private theorem two_sites (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hx : site f g l a) (hy : site f g l b)
    (hs : f.rootMultiplicity a = 13 ∧ g.rootMultiplicity a = 1 ∧ l.rootMultiplicity a = 2 ∧
      ((f.rootMultiplicity b = 2 ∧ g.rootMultiplicity b = 3 ∧ l.rootMultiplicity b = 6) ∨
       (f.rootMultiplicity b = 1 ∧ g.rootMultiplicity b = 20 ∧ l.rootMultiplicity b = 3))) :
    Shape f g := by
  have hh (z : K) := h.isolated (t := z) hx hy hab
  have hf := Good.pair h.f0 ha hb hab (fun z h₁ h₂ => (hh z h₁ h₂).1)
  have hg := Good.pair h.g0 ha hb hab (fun z h₁ h₂ => (hh z h₁ h₂).2.1)
  have hl := Good.pair h.l0 ha hb hab (fun z h₁ h₂ => (hh z h₁ h₂).2.2)
  obtain ⟨hi,hj,hk,hs⟩ := hs
  rw [hi] at hf
  rw [hj,pow_one] at hg
  rw [hk] at hl
  rcases hs with ⟨ht,hu,hv⟩|⟨ht,hu,hv⟩
  · rw [ht] at hf
    rw [hu] at hg
    rw [hv] at hl
    rw [hf,hg,hl] at h
    rw [hf,hg]
    exact .positive (by simp [ha]) (positive h)
  rw [ht,pow_one] at hf
  rw [hu] at hg
  rw [hv] at hl
  rw [hf,hg,hl] at h
  rw [hf,hg]
  exact .mixed (by simp [ha]) (by simp [hb]) (mixed h)

theorem shape : Shape f g := by
  obtain ⟨a,ha,hx⟩ := h.active_kind
  by_cases he : ∃ b, a ≠ b ∧ site f g l b
  · obtain ⟨b,hab,hy⟩ := he
    have hb : b ≠ 0 := by
      intro ho
      have ht : f.rootMultiplicity b = 0 := rootMultiplicity_eq_zero
        (by simp [ho,IsRoot,← coeff_zero_eq_eval_zero,h.f0])
      unfold site Kind at hy
      omega
    rcases h.pair_kind hx hy hab with hs|hs
    · exact h.two_sites ha hb hab hx hy hs
    exact h.two_sites hb ha hab.symm hy hx hs
  have hu (b : K) (hb : a ≠ b) := (h.at_point b).resolve_right (fun hy => he ⟨b,hb,hy⟩)
  have hf := Good.single h.f0 ha (fun t x => (hu t x).1)
  have hg := Good.single h.g0 ha (fun t x => (hu t x).2.1)
  have hl := Good.single h.l0 ha (fun t x => (hu t x).2.2)
  have hn : -a⁻¹ ≠ 0 := by simp [ha]
  rcases hx with ⟨hi,hj,hk⟩|⟨hi,hj,hk⟩|⟨hi,hj,hk⟩|⟨hi,hj,hk⟩|⟨hi,hj,hk⟩
  all_goals
    rw [hi] at hf
    rw [hj] at hg
    rw [hk] at hl
    rw [hf,hg,hl] at h
    rw [hf,hg]
  · rw [pow_one]; exact .negative hn
  · exact (middle_two hn h).elim
  · have hz : L (0:K) = 1 := by simp [Good.linear]
    have ht : Special (L (-a⁻¹)^13*L 0^2) (L (-a⁻¹)*L 0^3) (L (-a⁻¹)^2*L 0^6) := by
      simpa [hz] using h
    simpa [hz] using Shape.positive hn (positive ht)
  · exact (middle_fourteen hn h).elim
  have ht : Special (L (-a⁻¹)^13*L (-a⁻¹)^2) (L (-a⁻¹)*L (-a⁻¹)^3)
      (L (-a⁻¹)^2*L (-a⁻¹)^6) := by
    rw [← pow_add,← pow_add,← pow_succ']
    exact h
  simpa only [← pow_add,← pow_succ'] using Shape.positive hn (positive ht)

end Special

end J2.Fifteen37
