module

public import J2.Path.Witness
import J2.ThreeNinetyOne.Eleven.ShortEliminate

/-! # The last route with degree pair (312, 390) -/

@[expose] public section
namespace J2.ThreeNinetyOne

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem track11 (g : Routed P Q H z 4 5 66 12 66 12 6 1 6 5 11 ⟨66,6,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc⟩ := Eleven.conditions g
  exact hc.impossible

end J2.ThreeNinetyOne
