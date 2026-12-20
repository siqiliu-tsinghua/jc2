module

public import J2.Octuple363.Early
public import J2.Minors.RankJet
public import J2.RationalMinors.Cap

/-! # Finite precision for the four tests at an octuple root -/

@[expose] public section
noncomputable section
namespace J2.RationalMinors
open Polynomial Minors

variable {K : Type*} [Field K] {M : ℕ → K[X]} {m w u e N d h b n : ℕ}

theorem Cap.cut (hc : Cap m w u e N d M) (hh : 0 < h) (hs : h ≤ d+1)
    (he : h*e+h*h*u ≤ n+b) (hn : n*m < h*h*w) :
    Minors.Cut M h b N := by
  intro hd
  apply X_pow_dvd_iff.mpr
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases ht : i < b
    · exact X_pow_dvd_iff.mp hd _ ht
    exact hc hh hs hi (by omega : h*e+h*h*u ≤ n+i) hn
      (X_pow_dvd_iff.mpr (fun j hj => ih j hj (by omega)))

end J2.RationalMinors

namespace J2.Octuple363
open Polynomial Minors

variable {K : Type*} [Field K] {M : ℕ → K[X]}

/-- Precision 140 suffices to retain 128, 58, then 15 coefficients at the three steps. -/
structure Cuts (M : ℕ → K[X]) : Prop where
  first : Minors.Cut M 1 13 140
  second : Minors.Cut M 2 26 140
  third : Minors.Cut M 3 40 140
  fourth : Minors.Cut M 4 54 140

theorem Cap.cuts (h : Cap M) : Cuts M := by
  refine ⟨.of_degree ?_,.of_degree (Nat.lt_succ_of_le h.second),
    .of_degree (Nat.lt_succ_of_le h.third),.of_degree (Nat.lt_succ_of_le h.fourth)⟩
  simpa [principalDet,Matrix.det_fin_one,block] using Nat.lt_succ_of_le h.first

theorem Cuts.of_profile (h : RationalMinors.Cap 756 2016 3 12 140 3 M) : Cuts M :=
  ⟨h.cut (n := 2) (by decide) (by decide) (by decide) (by decide),
   h.cut (n := 10) (by decide) (by decide) (by decide) (by decide),
   h.cut (n := 23) (by decide) (by decide) (by decide) (by decide),
   h.cut (n := 42) (by decide) (by decide) (by decide) (by decide)⟩

theorem Cuts.zero (h : Cuts M) (r : Early M) (hz : (M 0).coeff 12 = 0) :
    (M 1).coeff 13 = 0 := by
  have he : X^140 ∣ M 0 := by
    have hs := h.first
    simpa [Minors.Cut,principalDet,Matrix.det_fin_one,block] using
      hs (by simpa [principalDet,Matrix.det_fin_one,block] using extend r.low hz)
  have hd : X^140 ∣ M 0*M 2 - M 1*M 1 := by
    have ht : X^26 ∣ M 1*M 1 := by
      rw [show 26 = 13+13 by decide,pow_add]
      exact mul_dvd_mul r.one r.one
    have hh := h.second
    simp only [Minors.Cut,principalDet,Matrix.det_fin_two,block,Matrix.of_apply] at hh
    apply hh
    exact dvd_sub (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide : 26 ≤ 140)).trans he) _) ht
  have hm : X^140 ∣ 1*(M 1)^2 := by
    simpa [pow_two] using dvd_sub (dvd_mul_of_dvd_left he (M 2)) hd
  exact X_pow_dvd_iff.mp (remove_power hm (i := 0) (by simp) (by decide)
    (l := 14) (by decide)) _ (by decide)

theorem Cuts.high (h : Cuts M) (r : Early M) (hz : (M 0).coeff 12 ≠ 0)
    (hs : (M 2).coeff 13 = 0) : (M 4).coeff 14 = 0 := by
  obtain ⟨t,ht,he⟩ := ratio_jet (k := 1) r.low hz r.one 140
  have hp : ∀ j, X^(12+1*j) ∣ M 0*t^j := progression r.low ht
  have h₂ : X^128 ∣ M 2-M 0*t^2 := by
    apply principal_jet (n := 1) (k := 14) (by decide) _ h.second (by decide)
      r.low hz (dvd_sub (extend r.two hs) (hp 2)) (by decide)
    intro j hj
    interval_cases j
    · simp
    simpa using he
  have h₃ : X^58 ∣ M 3-M 0*t^3 := by
    apply principal_jet (n := 2) (k := 14) (by decide) _ (h.third.lower (by decide : 128 ≤ 140))
      (by decide) r.low hz
      (dvd_sub r.three ((pow_dvd_pow _ (by decide : 14 ≤ 12+1*3)).trans (hp 3))) (by decide)
    intro j hj
    interval_cases j
    · simp
    · simpa using (pow_dvd_pow _ (by decide : 128 ≤ 140)).trans he
    exact h₂
  have h₄ : X^15 ∣ M 4-M 0*t^4 := by
    apply principal_jet (n := 3) (k := 14) (by decide) _ (h.fourth.lower (by decide : 58 ≤ 140))
      (by decide) r.low hz
      (dvd_sub r.four ((pow_dvd_pow _ (by decide : 14 ≤ 12+1*4)).trans (hp 4))) (by decide)
    intro j hj
    interval_cases j
    · simp
    · simpa using (pow_dvd_pow _ (by decide : 58 ≤ 140)).trans he
    · exact (pow_dvd_pow _ (by decide : 58 ≤ 128)).trans h₂
    exact h₃
  have hm : X^15 ∣ M 4 := by
    simpa using dvd_add h₄ ((pow_dvd_pow _ (by decide : 15 ≤ 12+1*4)).trans (hp 4))
  exact X_pow_dvd_iff.mp hm _ (by decide)

end J2.Octuple363
