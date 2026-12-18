module

public import J2.Split360.Nine.End
public import J2.Split360.Sixteen

/-! # Two split horizontal profiles at degree 360 -/

@[expose] public section
noncomputable section
namespace J2.Split360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem track9 (g : Routed P Q H z 3 5 60 12 30 12 3 1 6 2 10 ⟨30,3,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨b,u,v,J,d⟩ := Nine.board h g.centered
  exact d.impossible

end J2.Split360
