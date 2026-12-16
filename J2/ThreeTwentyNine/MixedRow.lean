module

public import J2.ThreeTwentyNine.Table
public import J2.TwoEightyEight.Nine

/-! # Both horizontal multiplicities violate the weighted pole bound -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem mixedRow {m : ℕ} (hc : Centered P Q 2 3 96 12 m) (h₀ : m = 36 ∨ m = 44) : False := by
  apply TwoEightyEight.mixed_sites hc (by omega) (lo := 324) (hi := 329) (by decide)
    (by decide) (a := 8) (by decide) (by decide)
  rw [Sieve.to329]
  rcases h₀ with rfl|rfl <;> decide +kernel

theorem ninth (g : Routed P Q H z 2 3 96 12 36 12 4 1 12 3 9 ⟨36,4,[]⟩) : False := by
  exact mixedRow g.centered (.inl rfl)

theorem eleventh (g : Routed P Q H z 2 3 96 12 44 12 4 1 4 3 7 ⟨44,4,[]⟩) : False := by
  exact mixedRow g.centered (.inr rfl)

end J2.ThreeTwentyNine
