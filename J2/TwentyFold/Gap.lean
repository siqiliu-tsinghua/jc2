module

public import J2.GD.TerminalValue
public import J2.GD.Jet.CubicGap
public import J2.GD.Jet.Truncate

/-! # A terminal square root must have a nonzero seventh or eighth coefficient -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K]
    {P Q H U V R : Plane K} {f g : K[X]} {z J a u : K} {i j m n : ℕ} {w : Weight}

variable {A B S : K[X]} {L : K}

omit [CharZero K] in
private theorem small (t : Terminal 2 3 20 3 33 A B f g u L) :
    f.natDegree = 13 ∧ g.natDegree = 20 := by
  obtain ⟨a,ha,he⟩ := t.bracket
  have hx := theta_le 3 2 f g
  rw [he,natDegree_C_mul ha,natDegree_X_pow] at hx
  have hf := t.small.low
  have hg := t.large.low
  exact ⟨by omega,by omega⟩

/-- With two missing coefficients the cubic gap leaves a zero second
remainder and a polynomial of degree at most two whose square has order six. -/
theorem gap (t : Terminal 2 3 20 3 33 A B f g u L) (h : Jet 1 2 9 f S)
    (hd : S.natDegree < 9) (h₇ : S.coeff 7 = 0) (h₈ : S.coeff 8 = 0) : False := by
  have hs : S.natDegree ≤ 6 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases (show i = 7 ∨ i = 8 ∨ S.natDegree < i by omega) with rfl|rfl|hi
    · exact h₇
    · exact h₈
    exact coeff_eq_zero_of_natDegree_lt hi
  obtain ⟨hf,hg⟩ := small t
  obtain ⟨M,hm⟩ := (show X^9 ∣ f-S^2 by
    rw [← neg_sub]
    simpa only [pow_one] using dvd_neg.mpr h.agree)
  have ha := sub_eq_iff_eq_add'.mp hm
  have hn : M ≠ 0 := by
    intro he
    rw [ha,he,mul_zero,add_zero,natDegree_pow] at hf
    omega
  have hd' := natDegree_sub_le f (S^2)
  rw [hm,natDegree_X_pow_mul _ hn,hf,natDegree_pow] at hd'
  have hj : Jet 3 2 (3*9+6) f g := t.jet
  obtain ⟨U,hu⟩ := hj.cubic_tail h.value (by decide) ha
  obtain ⟨Z,hz,he⟩ := hj.cubic_gap h.value (by decide) ha hu
  have hdU : U.natDegree ≤ 2 := by
    by_cases hU : U = 0
    · simp [hU]
    have h₁ : (8*g-(8*S^3+12*S*X^9*M)).natDegree ≤ 20 := by
      apply (natDegree_sub_le ..).trans
      refine max_le (natDegree_mul_le.trans ?_) ((natDegree_add_le ..).trans
        (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)))
      · rw [natDegree_ofNat,hg]
      · rw [natDegree_ofNat,natDegree_pow]; omega
      · refine (Nat.add_le_add natDegree_mul_le le_rfl).trans ?_
        have h₂ : (12*S).natDegree ≤ S.natDegree := by
          simpa only [natDegree_ofNat,zero_add] using
            (natDegree_mul_le (p := 12) (q := S))
        rw [natDegree_X_pow]
        omega
    rw [show 8*g-(8*S^3+12*S*X^9*M) = 3*((X^9)^2*U) by linear_combination hu,
      natDegree_mul (by norm_num) (mul_ne_zero (pow_ne_zero _ (pow_ne_zero 9 X_ne_zero)) hU),
      natDegree_ofNat,natDegree_mul (pow_ne_zero _ (pow_ne_zero 9 X_ne_zero)) hU,
      natDegree_pow,natDegree_X_pow] at h₁
    omega
  have hZ : Z = 0 := by
    by_contra hZ
    have hl := (natDegree_sub_le (M^2) (S*U)).trans (max_le_max le_rfl natDegree_mul_le)
    rw [hz,natDegree_X_pow_mul _ hZ,natDegree_pow] at hl
    omega
  rw [hZ,mul_zero,sub_zero] at he
  have hU : U = 0 := by
    by_contra hU
    have hi := natDegree_le_of_dvd he (pow_ne_zero 2 hU)
    rw [natDegree_X_pow,natDegree_pow] at hi
    omega
  rw [hU,hZ,mul_zero,sub_zero,mul_zero] at hz
  exact pow_ne_zero 2 hn hz

end J2.TwentyFold
