module

public import J2.ThreeEightyNine.FiveZeros

/-! # A cubic test with seven initial moments equal to zero -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {H L F : K[X]} {l d e : ℕ} {M W : K[X]} {r : K}

namespace Five

theorem cubic_test (g : Five P Q R T f J A) (ht : Tests T A (F*M) z)
    (h : Mother f F L W r) (hm : M.Monic) (hd : M.natDegree = 2) :
    ∃ D : K[X], D.Monic ∧ D.natDegree = 3 ∧
      ∀ j < 7, (twist (row T 4) (F*D) - A • twist (row T 3) (X-C z)) (X^j) = 0 := by
  let Z := X-C z
  let H := F*M
  let b := (row T 4 (H*(Z*X^4)) - A * row T 3 (Z*X^4)) / row T 4 (F*X^4)
  let D := Z*M-C b
  have hdeg : (Z*M).natDegree = 3 := by
    rw [natDegree_mul (monic_X_sub_C z).ne_zero hm.ne_zero,natDegree_X_sub_C,hd]
  have hdeg' : (C b).natDegree < (Z*M).natDegree := by rw [hdeg,natDegree_C]; decide
  have hm' : D.Monic := by
    unfold D
    rw [sub_eq_add_neg]
    apply ((monic_X_sub_C z).mul hm).add_of_left
    rw [degree_neg,degree_eq_natDegree ((monic_X_sub_C z).mul hm).ne_zero]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hdeg')
  refine ⟨D,hm',(natDegree_sub_eq_left_of_natDegree_lt hdeg').trans hdeg,?_⟩
  let ν := twist (row T 4) (F*D) - A • twist (row T 3) Z
  have he (U : K[X]) : ν U =
      (row T 4 (H*(Z*U)) - A * row T 3 (Z*U)) - b * row T 4 (F*U) := by
    change row T 4 (F*D*U) - A * row T 3 (Z*U) = _
    rw [show F*D*U = H*(Z*U)-C b*(F*U) by unfold D H; ring,map_sub,← smul_eq_C_mul,
      map_smul,smul_eq_mul]
    ring
  let μ := twist (row T 4) H - A • row T 3
  have hμ (G : K[X]) (hg : G.natDegree < 5) : μ G = 0 := by
    rw [extract μ hg.le (simple_zero ht),coeff_eq_zero_of_natDegree_lt hg,zero_mul]
  have hv (j : ℕ) (hj : j < 5) : ν (X^j) = 0 := by
    rw [he]
    by_cases hj' : j = 4
    · subst j
      rw [show b*row T 4 (F*X^4) = _ from div_mul_cancel₀ _ (g.at_seven h),sub_self]
    change μ (Z*X^j) - b*row T 4 (F*X^j) = 0
    rw [hμ _ (by
      rw [natDegree_mul_X_pow _ (monic_X_sub_C z).ne_zero,natDegree_X_sub_C]; omega),
      g.short 1 (by rw [natDegree_mul_X_pow _ h.cubic.ne_zero,h.three]; omega),
      mul_zero,sub_zero]
  have hh (i : ℕ) (hi : i ≤ 1) : ν (H*Z^i) = 0 := by
    rw [he,show H*(Z*(H*Z^i)) = Z^(i+1)*H*H by ring,g.center_zero ht h rfl i hi]
    have h₀ (U : K[X]) : row T 3 (F*U) = 0 := by
      simpa using g.toThree.full_denominator h (r:=0) (by decide) U
    have h₁ : row T 4 (H*(F*Z^i)) = 0 := by
      have h₂ := hμ (F*Z^i) (lt_of_le_of_lt natDegree_mul_le (by
        rw [h.three,natDegree_pow,natDegree_X_sub_C]; omega))
      change row T 4 (H*(F*Z^i)) - A * row T 3 (F*Z^i) = 0 at h₂
      simpa only [h₀,mul_zero,sub_zero] using h₂
    rw [show Z*(H*Z^i) = F*(Z*M*Z^i) by unfold H; ring,h₀,
      show F*(H*Z^i) = H*(F*Z^i) by ring,h₁]
    ring
  have hH : H.Monic := h.cubic.mul hm
  have hH' : H.natDegree = 5 := by
    rw [show H = F*M from rfl,natDegree_mul h.cubic.ne_zero hm.ne_zero,h.three,hd]
  have h5 (j : ℕ) (hj : j < 6) : ν (X^j) = 0 := by
    by_cases hl : j < 5
    · exact hv j hl
    obtain rfl : j = 5 := by omega
    have e := extract ν hH'.le hv
    rw [← hH',hH.coeff_natDegree,one_mul,← mul_one H,← pow_zero Z,hh 0 (by decide)] at e
    simpa only [pow_zero,mul_one,hH'] using e.symm
  intro j hj
  by_cases hl : j < 6
  · exact h5 j hl
  obtain rfl : j = 6 := by omega
  have ha : (H*Z^1).Monic := hH.mul ((monic_X_sub_C z).pow _)
  have ha' : (H*Z^1).natDegree = 6 := by
    rw [pow_one,natDegree_mul hH.ne_zero (monic_X_sub_C z).ne_zero,hH',natDegree_X_sub_C]
  have e := extract ν ha'.le h5
  have hh' := ha.coeff_natDegree
  rw [ha'] at hh'
  rw [hh 1 le_rfl,hh',one_mul] at e
  exact e.symm

end Five

end J2.ThreeEightyNine.Eights
