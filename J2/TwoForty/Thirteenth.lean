module

public import J2.TwoTwentyFour.Eighth
public import J2.Residue.SingleSeries

/-! # The 44/12 triple clusters with a complementary light root -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T : Plane K} {z : K} {g a : ℕ}

theorem triples (h : Branch P Q H z g 3 4 44 12 4 1 4 3 3)
    (hh : Horizontal P Q T 3 4 a 12) (ha : 36 < a)
    (hs : ∀ t : K, t ≠ 0 → (row T).rootMultiplicity t ≤ 12) : False := by
  obtain ⟨_,_,_,_,_,hf,hp,hb,hv⟩ := single_series h hh hs (by decide)
    (N := 40) (by decide) (e := 8) rfl (w := 4) (by decide) (.inr ⟨ha,by decide⟩)
  exact TwoTwentyFour.eighth_local h hf hp hb (hv 5 (by decide) (by decide))

theorem thirteenth (h : Branch P Q H z 60 3 4 44 12 4 1 4 3 3)
    (hc : Centered P Q 3 4 48 12 44) : False := by
  obtain ⟨T,hh⟩ := hc.toNormal.horizontal_data
  exact triples h hh (by decide) (hh.only_center hc (by decide))

end J2.TwoForty
