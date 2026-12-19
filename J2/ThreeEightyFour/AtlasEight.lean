module

public import J2.ThreeEightyFour.AtlasMidpoint
public import J2.Discriminant.Sixteen.End

/-! # Excluding the three separated twenty-threefold charts -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
    {A B M D E F G : K[X]} {u v z w J : K}

theorem eight (h : System 8 A B M D E F G u v z w J) : False := by
  obtain ⟨_,_,_,_,_,_,hh⟩ := h.model
  obtain ⟨_,hs⟩ := hh.system (by decide) (by decide)
  exact Discriminant.Sixteen.exclude hs

end J2.ThreeEightyFour.Atlas
