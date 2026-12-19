module

public import J2.ThreeEightyFour.Table
public import J2.ThreeEightyFour.TripleFive
public import J2.ThreeEightyFour.TripleSix

/-! # The two possible counts of triple points for (288,384) -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem track18 (g : Routed P Q H z 3 4 76 20 76 20 4 1 4 3 3 ⟨76,4,[]⟩) : False := by
  obtain ⟨n,A,F,L,T,R,c,α,hn,h⟩ := TripleColumn.system g.toBranch
  rcases hn with rfl|rfl
  · exact h.five
  exact h.six

end J2.ThreeEightyFour
