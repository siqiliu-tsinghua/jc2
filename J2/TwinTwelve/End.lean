module

public import J2.SevenReturn.End
public import J2.ElevenReturn.End
public import J2.TwinTwelve.Moments
public import J2.TwinTwelve.Mirror

/-! # All ten diagrams at the pair of twelvefold roots -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial Residue Cover Poles Cluster

variable {K : Type*} [Field K] {P Q H : Plane K} {z : K}
variable [CharZero K] [IsAlgClosed K]

theorem exclude (g : Routed P Q H z 2 3 84 28 84 28 7 2 28 5 12 ⟨84,28,[]⟩) : False := by
  obtain ⟨P,Q,f,a,b,J,h⟩ := input g
  rcases h.cases with ⟨H,u,v,hs⟩|hs|hs|hs
  · exact hs.exclude h
  · exact no_seven h hs
  · exact SevenReturn.exclude h hs
  exact ElevenReturn.exclude h hs

end J2.TwinTwelve
