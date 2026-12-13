module

public import J2.TwoTwentyFour.Fourth.Certificate

/-! # Exclusion of the common fourth and seventh degree table at (128,224) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem fourth (h : Branch P Q H z 32 4 7 24 8 4 1 8 3 6) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hi⟩ := Fourth.input h
  obtain ⟨_,_,_,_,hm⟩ := hi.model
  obtain ⟨_,hs⟩ := hm.solution
  exact Fourth.Certificate.impossible hs

end J2.TwoTwentyFour
