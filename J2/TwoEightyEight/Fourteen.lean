module

public import J2.TwoEightyEight.Table
public import J2.SevenPairs.Plain
public import J2.FivePairs.End
public import J2.CubicOrbit.End
public import J2.MixedOrbit.End

/-! # All four splittings of the column of multiplicity fourteen -/

@[expose] public section
noncomputable section
namespace J2.TwoEightyEight
open Polynomial Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R : Plane K} {z a J : K} {f W : Polynomial K}

theorem nineteenth (g : Routed P Q H z 3 4 56 16 56 16 4 1 8 3 14
    ⟨56,8,[]⟩) : False := by
  obtain ⟨U,V,R,F,J,a,b,h⟩ := SevenPairs.input g.toBranch
  obtain ⟨p,L,j,s,ho,hs⟩ := h.stage
  rcases hs with ⟨rfl,hm | hm⟩|⟨rfl,hm | hm⟩
  · exact FivePairs.no_five h s ⟨ho,hm⟩
  · have he : OuterFour.Split p L 4 := ⟨ho,.inr ⟨rfl,hm⟩⟩
    obtain ⟨_,_,_,_,_,_,_,q⟩ := he.problem s h
    exact MixedOrbit.impossible q
  · exact SevenPairs.no_plain h s ⟨L,ho,hm⟩
  have he : OuterFour.Split p L 0 := ⟨ho,.inl ⟨rfl,hm⟩⟩
  obtain ⟨_,_,_,_,_,_,_,q⟩ := he.problem s h
  exact CubicOrbit.impossible q

end J2.TwoEightyEight
