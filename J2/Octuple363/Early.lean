module

public import J2.Octuple363.Cap

/-! # Low-order consequences of the principal minor bounds -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

open Minors

variable {K : Type*} [Field K] {M : ℕ → K[X]}

structure Early (M : ℕ → K[X]) : Prop where
  low : X^12 ∣ M 0
  one : X^13 ∣ M 1
  two : X^13 ∣ M 2
  three : X^14 ∣ M 3
  four : X^14 ∣ M 4

theorem extend {n : ℕ} {f : K[X]} (hd : X^n ∣ f) (hc : f.coeff n = 0) : X^(n+1) ∣ f := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
  · exact hc
  exact X_pow_dvd_iff.mp hd i h

theorem Cap.zero (h : Cap M) (r : Early M) (hz : (M 0).coeff 12 = 0) : M 1 = 0 := by
  have e : M 0 = 0 := eq_zero_of_dvd_of_natDegree_lt (extend r.low hz) (by
    rw [natDegree_X_pow]; exact Nat.lt_succ_of_le h.first)
  have hd : (M 1*M 1).natDegree ≤ 25 := by
    simpa [principalDet,Matrix.det_fin_two,block,e] using h.second
  have hi : X^26 ∣ M 1*M 1 := by
    rw [show 26 = 13+13 by decide,pow_add]
    exact mul_dvd_mul r.one r.one
  exact mul_self_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hi (by
    rw [natDegree_X_pow]; exact Nat.lt_succ_of_le hd))

theorem Cap.high (h : Cap M) (r : Early M) (hz : (M 0).coeff 12 ≠ 0)
    (hs : (M 2).coeff 13 = 0) : (M 4).coeff 14 = 0 := by
  have hn : M 0 ≠ 0 := by intro he; simp [he] at hz
  obtain ⟨t,ht,he⟩ := first_ratio (k := 1) h.first r.low hn r.one
  have hp : ∀ j, X^(12+1*j) ∣ M 0*t^j := progression r.low ht
  have h₂ : M 2 = M 0*t^2 := by
    apply principal_step (n := 1) (k := 14) hn _ (Nat.lt_succ_of_le h.second)
      r.low (dvd_sub (extend r.two hs) (hp 2))
    intro j hj
    interval_cases j <;> simp [he]
  have h₃ : M 3 = M 0*t^3 := by
    apply principal_step (n := 2) (k := 14) hn _ (Nat.lt_succ_of_le h.third)
      r.low (dvd_sub r.three ((pow_dvd_pow _ (by decide : 14 ≤ 12+1*3)).trans (hp 3)))
    intro j hj
    interval_cases j <;> simp [he,h₂]
  have h₄ : M 4 = M 0*t^4 := by
    apply principal_step (n := 3) (k := 14) hn _ (Nat.lt_succ_of_le h.fourth)
      r.low (dvd_sub r.four ((pow_dvd_pow _ (by decide : 14 ≤ 12+1*4)).trans (hp 4)))
    intro j hj
    interval_cases j <;> simp [he,h₂,h₃]
  rw [h₄]
  exact X_pow_dvd_iff.mp (hp 4) _ (by decide)

end J2.Octuple363
