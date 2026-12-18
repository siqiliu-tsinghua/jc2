module

public import J2.CommonRow.Descendants
public import J2.Path.Apply

/-! # Three incompatible choices for the common index -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem six35 (g : Routed P Q H z 3 5 60 12 60 12 6 1 12 5 6 ⟨60,12,[]⟩) : False := by
  exact CommonRow.exclude g.toBranch 1 (by decide +kernel)

theorem six45 (g : Routed P Q H z 4 5 60 12 60 12 6 1 12 5 6 ⟨60,12,[]⟩) : False := by
  exact CommonRow.exclude g.toBranch 1 (by decide +kernel)

theorem ten23 (g : Routed P Q H z 2 3 100 20 100 20 7 1 40 6 10 ⟨100,20,[]⟩) : False := by
  exact CommonRow.exclude g.toBranch 1 (by decide +kernel)

end J2.ThreeSixty
