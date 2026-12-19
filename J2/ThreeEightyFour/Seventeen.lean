module

public import J2.ThreeEightyFour.WheelZoom

/-! # Exclusion of the eighteenth-order root in row 17 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

theorem track17 (g : Routed P Q H z 3 4 72 24 72 24 4 1 24 3 18 ⟨72,8,[]⟩) : False := by
  obtain ⟨_,_,_,_,h⟩ := Wheel.reduce g.toBranch
  obtain ⟨_,_,_,_,_,hs⟩ := h.descend
  obtain ⟨_,_,_,_,hm⟩ := hs.moved
  obtain ⟨_,_,_,ht⟩ := hm.place
  exact ht.toAngle.exclude

end J2.ThreeEightyFour
