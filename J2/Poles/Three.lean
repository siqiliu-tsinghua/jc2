module

public import J2.Poles.Forced

/-! # A column with three specified centers -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] {g f : Polynomial K} {t w : K} {a b c : ℕ}

theorem three_dvd (hg : g ≠ 0) (ht : t ≠ 0) (hw : w ≠ 0) (htw : t ≠ w)
    (h₀ : a ≤ g.rootMultiplicity 0) (h₁ : b ≤ g.rootMultiplicity t)
    (h₂ : c ≤ g.rootMultiplicity w) :
    X^a*(X-C t)^b*(X-C w)^c ∣ g := by
  have ht' := coprime_linear (v := X-C t) (z := 0) (by simp [ht])
  have hw' := coprime_linear (v := X-C w) (z := 0) (by simp [hw])
  have htw' := coprime_linear (v := X-C w) (z := t) (by simp [sub_ne_zero.mpr htw])
  rw [map_zero,sub_zero] at ht' hw'
  have h₀' := (le_rootMultiplicity_iff hg).mp h₀
  rw [map_zero,sub_zero] at h₀'
  exact (hw'.pow.mul_left htw'.pow).mul_dvd
    (ht'.pow.mul_dvd h₀' ((le_rootMultiplicity_iff hg).mp h₁)) ((le_rootMultiplicity_iff hg).mp h₂)

theorem three_exact (hf : f.Monic) (hd : f.natDegree = a+b+c)
    (ht : t ≠ 0) (hw : w ≠ 0) (htw : t ≠ w)
    (h₀ : f.rootMultiplicity 0 = a) (h₁ : f.rootMultiplicity t = b)
    (h₂ : f.rootMultiplicity w = c) :
    f = X^a*(X-C t)^b*(X-C w)^c := by
  have m₀ := monic_X_pow (R := K) a
  have m₁ := (monic_X_sub_C t).pow b
  have m₂ := (monic_X_sub_C w).pow c
  refine eq_of_monic_of_dvd_of_natDegree_le ((m₀.mul m₁).mul m₂) hf
    (three_dvd hf.ne_zero ht hw htw h₀.ge h₁.ge h₂.ge) ?_
  rw [(m₀.mul m₁).natDegree_mul m₂,m₀.natDegree_mul m₁,hd]
  simp

end J2.Poles
