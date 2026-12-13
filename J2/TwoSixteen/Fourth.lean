module

public import J2.TwoSixteen.Table
public import J2.Seven.Single
public import J2.Path.UniqueCenter

/-! # The sevenfold track at degree 216 -/

@[expose] public section
noncomputable section
namespace J2.TwoSixteen
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem fourth (h : Branch P Q H z 72 2 3 44 12 4 1 4 3 7)
    (hc : Centered P Q 2 3 60 12 44) : False := by
  obtain ⟨T,hh⟩ := hc.toNormal.horizontal_data
  refine Seven.exclude_single h (by decide) (by decide +kernel) hh ?_ (by decide)
  apply hh.unique_by_tracks hc (lo := 216) (hi := 219) (by decide) (by decide)
  rw [to219]
  decide +kernel

end J2.TwoSixteen
