module

public import J2.GD.Jet.Pair
public import J2.Poles.Factors

/-! # Recovering the quadratic parameter from the first two clock moments -/

@[expose] public section
noncomputable section
namespace J2.OneFortySeven
open GD Polynomial

variable {K : Type*} [Field K] {f S : Polynomial K} {w t : K}

theorem three_roots (hf : f.Monic) (hd : f.natDegree = 6)
    (h₀ : f.rootMultiplicity 0 = 1) (hw : f.rootMultiplicity w = 4) (hn : w ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ t ≠ w ∧ f = (X-C w)^4*(X*(X-C t)) :=
  Poles.three_roots hf hd h₀ hw hn

variable [CharZero K]

theorem two_moments (h : Clock 2 3 f S 1) (hf : f.Monic) (hd : f.natDegree = 6)
    (he : f = (X-C w)^4*(X*(X-C t))) (wn : w ≠ 0) (tn : t ≠ 0) (tw : t ≠ w) :
    ∃ b : K, ∀ j : ℕ, 0 < j → j < 3 → 5*w^j-t^j = 3*b^j := by
  obtain ⟨b,hb⟩ := GD.pair h hf (by rw [hd]) (a := 1) (r := 4) (s := 1)
    (by decide) (by decide) (by decide) (by rw [he]; ring) wn tn tw
  refine ⟨b,fun j hj hl => ?_⟩
  have hh := hb j hj hl
  push_cast at hh
  linear_combination hh

theorem quadratic (h : Clock 2 3 f S 1) (hf : f.Monic) (hd : f.natDegree = 6)
    (he : f = (X-C w)^4*(X*(X-C t))) (wn : w ≠ 0) (tn : t ≠ 0) (tw : t ≠ w) :
    2*(w/(w-t))^2+w/(w-t)+2 = 0 := by
  obtain ⟨b,hb⟩ := two_moments h hf hd he wn tn tw
  have h₁ := hb 1 (by decide) (by decide)
  have h₂ := hb 2 (by decide) (by decide)
  have hn := sub_ne_zero.mpr tw.symm
  field_simp
  linear_combination (5*w-t+3*b)/2*h₁-3/2*h₂

end J2.OneFortySeven
