module

public import J2.ThreeEightyFour.Atlas.Thirteen.Eight.End

/-! # Exclusion of the thirteenfold orbit with the central elevenfold root -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {A B M D E F G : K[X]} {u v z w J : K}

theorem four (h : System 4 A B M D E F G u v z w J) : False := by
  obtain ⟨_,hs⟩ := Thirteen.data h rfl
  exact Thirteen.Eight.exclude hs

end J2.ThreeEightyFour.Atlas
