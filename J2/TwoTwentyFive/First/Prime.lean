module

public import J2.TwoTwentyFive.First.Frobenius
public import J2.Check.Monic

/-! # A place above 43 at the specified quadratic coefficient -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFive.Full
open Check.Packed Good IsLocalRing Polynomial

theorem irreducible : Irreducible (monicVal (X : ℤ[X]) coefficients) := by
  obtain ⟨hm,hd⟩ := monic_degree coefficients
  apply irreducible_of_no_fixed (by decide : Nat.Prime 113) hm (by rw [hd]; decide)
  intro K _ _ x hx n hn hle
  rw [monic_eval] at hx
  have hf : Encodes x relation 0 := hx ▸ monic_ok (by decide : 0 < 113) x coefficients
  rw [hd] at hle
  change n ≤ 15 at hle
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
  · exact not_fixed (by decide) hf fixed11
  · exact not_fixed (by decide) hf fixed12
  · exact not_fixed (by decide) hf fixed13
  · exact not_fixed (by decide) hf fixed14
  · exact not_fixed (by decide) hf fixed15

theorem place {K : Type*} [Field K] [CharZero K] {b : K}
    (h : monicVal (202885350*b) coefficients = 0) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 43 ∧ Red A b 5 := by
  have he : monicVal ((↑(202885350:ℕ):K)*b) coefficients = 0 := by
    norm_num only [Nat.cast_ofNat]
    exact h
  simpa only [Nat.cast_ofNat] using at_prime (r := 5) (by decide : Nat.Prime 43)
    (by decide) irreducible he (by decide +kernel)

end J2.TwoTwentyFive.Full
