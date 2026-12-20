module

public import J2.FourHundred.FifteenThreeClose

/-! # Exclusion of track 23 at degree 400 -/

@[expose] public section
namespace J2.FourHundred
open Polynomial Residue Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K}

theorem track23 (h : Routed P Q H z 3 5 60 20 60 20 4 1 20 3 15 ⟨60,20,[]⟩) : False := by
  obtain ⟨U,V,g,σ,κ,k,e⟩ := FifteenThree.board h
  exact (k.system e).impossible

end J2.FourHundred
