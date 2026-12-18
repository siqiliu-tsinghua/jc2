module

public import J2.ThreeSixty.Table
public import J2.TwoEightyEight.Nine
public import J2.ThreeThirtyNine.PairEight

/-! # Two horizontal orders and a pair of eightfold poles -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem mixedRow {m : ℕ} (hc : Centered P Q 2 3 108 12 m) (h₀ : m = 36 ∨ m = 44) : False := by
  apply TwoEightyEight.mixed_sites hc (by omega) (lo := 360) (hi := 360) (by decide)
    (by decide) (a := 9) (by decide) (by decide)
  rw [Sieve.to360]
  rcases h₀ with rfl|rfl <;> decide +kernel

theorem mixedNine (g : Routed P Q H z 2 3 108 12 36 12 4 1 12 3 9 ⟨36,4,[]⟩) : False := by
  exact mixedRow g.centered (.inl rfl)

theorem mixedSeven (g : Routed P Q H z 2 3 108 12 44 12 4 1 4 3 7 ⟨44,4,[]⟩) : False := by
  exact mixedRow g.centered (.inr rfl)

theorem pair_eight (g : Routed P Q H z 2 3 96 24 88 24 4 1 8 3 8 ⟨88,8,[]⟩) : False := by
  obtain ⟨U,V,f,J,x,h⟩ := RatioMoment.input g.toBranch g.centered (n := 1) (p := 1)
    (e := 12) (l := 2) (by decide) (by decide) rfl rfl (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)
  exact ThreeThirtyNine.joined_pair_eight h

end J2.ThreeSixty
