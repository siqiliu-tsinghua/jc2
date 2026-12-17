module

public import J2.CommonRow.Descendants
public import J2.Path.Apply

/-! # Two stages of common-index descent at the eighteenfold root -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyNine
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T : Plane K} {z : K}

theorem eighteen (g : Routed P Q H z 3 4 60 24 60 24 3 1 12 2 18 ⟨60,6,[]⟩) : False := by
  exact CommonRow.exclude g.toBranch 2 (by decide +kernel)

end J2.ThreeThirtyNine
