module

public import J2.TwoTwentyEight.Elimination
public import J2.Check.Monic

/-! # Choosing the simultaneous reduction of the light quadratic -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Check Check.Packed Good IsLocalRing Polynomial

namespace ClockSystem

theorem irreducible : Irreducible (monicVal (X : ℤ[X]) coefficients) := by
  obtain ⟨hm,hd⟩ := monic_degree coefficients
  apply irreducible_of_no_fixed (by decide : Nat.Prime 19) hm (by rw [hd]; decide)
  intro K _ _ x hx n hn hle
  rw [monic_eval] at hx
  have hf : Encodes x relation 0 := hx ▸ monic_ok (by decide : 0 < 19) x coefficients
  rw [hd] at hle
  change n ≤ 10 at hle
  interval_cases n
  · exact not_fixed (by decide) hf fixed1
  · exact not_fixed (by decide) hf fixed2
  · exact not_fixed (by decide) hf fixed3
  · exact not_fixed (by decide) hf fixed4
  · exact not_fixed (by decide) hf fixed5
  · exact not_fixed (by decide) hf fixed6
  · exact not_fixed (by decide) hf fixed7
  · exact not_fixed (by decide) hf fixed8
  · exact not_fixed (by decide) hf fixed9
  · exact not_fixed (by decide) hf fixed10

theorem transfer {K : Type*} [Field K] [CharZero K] {σ : ℕ → K} {p r t : ℕ}
    (h : Zeroes σ rows) (hp : Nat.Prime p) (hn : ¬p ∣ 264)
    (hr : monicVal (↑(264*r:ℕ) : ZMod p) coefficients = 0)
    (hd : Horner.val (r:ZMod p) linearD ≠ 0)
    (ht : Horner.val (r:ZMod p) linearD*t+Horner.val (r:ZMod p) linearR = 0) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) p ∧ Red A (σ 3) r ∧ Red A (σ 2) t := by
  have hz : Zeroes σ equations := by
    intro p hp
    simp only [equations,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact h.identity gap9
    · exact h.identity gap10
  have h₁ := hz.identity principal
  have h₂ := hz.identity linear
  rw [Horner.monic_eval,value_prime _ (by decide : Nat.Prime 3)] at h₁
  rw [Horner.linear_eval,value_prime _ (by decide : Nat.Prime 3),
    value_prime _ (by decide : Nat.Prime 2)] at h₂
  obtain ⟨A,hA,ha⟩ := at_prime hp hn irreducible h₁ hr
  exact ⟨A,hA,ha,Horner.solve hp ha h₂ hd ht⟩

theorem choice {K : Type*} [Field K] [CharZero K] {σ : ℕ → K}
    (h : Zeroes σ rows) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 139 ∧ Red A (σ 3) 17 ∧ Red A (σ 2) 137 := by
  simpa only [Nat.cast_ofNat] using transfer (r := 17) (t := 137) h (by decide : Nat.Prime 139)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
theorem split_prime : Nat.Prime 5189 := by decide +kernel

theorem split_choice {K : Type*} [Field K] [CharZero K] {σ : ℕ → K}
    (h : Zeroes σ rows) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 5189 ∧ Red A (σ 3) 60 ∧ Red A (σ 2) 4215 := by
  simpa only [Nat.cast_ofNat] using transfer (r := 60) (t := 4215) h
    split_prime
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end ClockSystem

end J2.TwoTwentyEight
