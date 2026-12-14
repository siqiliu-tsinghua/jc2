module

public import J2.TwoTwentyEight.Place
public import J2.TwoTwentyEight.Operator

/-! # The two normalized light coefficients at the chosen place -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Check Good IsLocalRing Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K} {a b : K}

namespace ClockSystem

def samples (a b : K) (T : Polynomial K) : ℕ → K
  | 2 => b
  | 3 => a
  | 5 => T.coeff 0
  | 7 => T.coeff 1
  | 11 => T.coeff 2
  | 13 => T.coeff 3
  | 17 => T.coeff 4
  | 19 => T.coeff 5
  | 23 => T.coeff 6
  | 29 => T.coeff 7
  | 31 => T.coeff 8
  | _ => 0

set_option maxHeartbeats 1200000 in
omit [CharZero K] [IsAlgClosed K] in
theorem read (hd : T.natDegree = 8) (h : drift a b T = 1) :
    Zeroes (samples a b T) rows := by
  have h₉ := coeff_eq_zero_of_natDegree_lt (show T.natDegree < 9 by omega)
  have h₁₀ := coeff_eq_zero_of_natDegree_lt (show T.natDegree < 10 by omega)
  have he (i : ℕ) := congrArg (fun p : Polynomial K => p.coeff i) h
  have pair {m i j : ℕ} (hi : Nat.Prime i) (hj : Nat.Prime j) (hm : m = i*j) :
      Check.value (samples a b T) m = samples a b T i * samples a b T j := by
    rw [hm,value_mul,value_prime _ hi,value_prime _ hj]
  intro p hp
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  <;> [have hu := he 0; have hu := he 1; have hu := he 2; have hu := he 3;
       have hu := he 4; have hu := he 5; have hu := he 6; have hu := he 7;
       have hu := he 8; have hu := he 9; have hu := he 10]
  all_goals
    norm_num [drift,coeff_X_pow_mul',coeff_eulerOp,coeff_one,h₉,h₁₀] at hu
    norm_num [Check.eval,value_one,samples,
      value_prime _ (by decide : Nat.Prime 5),
      value_prime _ (by decide : Nat.Prime 7),
      value_prime _ (by decide : Nat.Prime 11),
      value_prime _ (by decide : Nat.Prime 13),
      value_prime _ (by decide : Nat.Prime 17),
      value_prime _ (by decide : Nat.Prime 19),
      value_prime _ (by decide : Nat.Prime 23),
      value_prime _ (by decide : Nat.Prime 29),
      value_prime _ (by decide : Nat.Prime 31),
      pair (m := 10) (by decide : Nat.Prime 2) (by decide : Nat.Prime 5) rfl,
      pair (m := 14) (by decide : Nat.Prime 2) (by decide : Nat.Prime 7) rfl,
      pair (m := 22) (by decide : Nat.Prime 2) (by decide : Nat.Prime 11) rfl,
      pair (m := 26) (by decide : Nat.Prime 2) (by decide : Nat.Prime 13) rfl,
      pair (m := 34) (by decide : Nat.Prime 2) (by decide : Nat.Prime 17) rfl,
      pair (m := 38) (by decide : Nat.Prime 2) (by decide : Nat.Prime 19) rfl,
      pair (m := 46) (by decide : Nat.Prime 2) (by decide : Nat.Prime 23) rfl,
      pair (m := 58) (by decide : Nat.Prime 2) (by decide : Nat.Prime 29) rfl,
      pair (m := 62) (by decide : Nat.Prime 2) (by decide : Nat.Prime 31) rfl,
      pair (m := 15) (by decide : Nat.Prime 3) (by decide : Nat.Prime 5) rfl,
      pair (m := 21) (by decide : Nat.Prime 3) (by decide : Nat.Prime 7) rfl,
      pair (m := 33) (by decide : Nat.Prime 3) (by decide : Nat.Prime 11) rfl,
      pair (m := 39) (by decide : Nat.Prime 3) (by decide : Nat.Prime 13) rfl,
      pair (m := 51) (by decide : Nat.Prime 3) (by decide : Nat.Prime 17) rfl,
      pair (m := 57) (by decide : Nat.Prime 3) (by decide : Nat.Prime 19) rfl,
      pair (m := 69) (by decide : Nat.Prime 3) (by decide : Nat.Prime 23) rfl,
      pair (m := 87) (by decide : Nat.Prime 3) (by decide : Nat.Prime 29) rfl,
      pair (m := 93) (by decide : Nat.Prime 3) (by decide : Nat.Prime 31) rfl]
    linear_combination hu

end ClockSystem

theorem Mother.place (hm : Mother f M) (h : Twin P Q R f J) :
    ∃ a b : K, b ≠ 0 ∧ M = C b⁻¹*quadratic a b ∧
      ∃ A : ValuationSubring K, CharP (ResidueField A) 139 ∧ Red A a 17 ∧ Red A b 137 := by
  obtain ⟨a,b,T,hb,he,hd,ht⟩ := hm.normal h
  exact ⟨a,b,hb,he,ClockSystem.choice (ClockSystem.read hd ht)⟩

theorem Mother.split_place (hm : Mother f M) (h : Twin P Q R f J) :
    ∃ a b : K, b ≠ 0 ∧ M = C b⁻¹*quadratic a b ∧
      ∃ A : ValuationSubring K, CharP (ResidueField A) 5189 ∧ Red A a 60 ∧ Red A b 4215 := by
  obtain ⟨a,b,T,hb,he,hd,ht⟩ := hm.normal h
  exact ⟨a,b,hb,he,ClockSystem.split_choice (ClockSystem.read hd ht)⟩

end J2.TwoTwentyEight
