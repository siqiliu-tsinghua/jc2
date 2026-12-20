module

public import J2.ThreeNinetyEight.Table
public import J2.TwoEightyEight.Nine

/-! # The weighted pole bound at the two horizontal centres -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem mixedRow {m : ℕ} (hc : Centered P Q 2 3 120 12 m) (h₀ : m = 36 ∨ m = 44) : False := by
  apply TwoEightyEight.mixed_sites hc (by omega) (lo := 396) (hi := 398) (by decide)
    (by decide) (a := 10) (by decide) (by decide)
  rw [Sieve.to398]
  rcases h₀ with rfl|rfl <;> decide +kernel

theorem track17 (g : Routed P Q H z 2 3 120 12 36 12 4 1 12 3 9 ⟨36,4,[]⟩) : False := by
  exact mixedRow g.centered (.inl rfl)

theorem track21 (g : Routed P Q H z 2 3 120 12 44 12 4 1 4 3 7 ⟨44,4,[]⟩) : False := by
  exact mixedRow g.centered (.inr rfl)

end J2.ThreeNinetyEight
