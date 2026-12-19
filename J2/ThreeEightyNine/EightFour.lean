module

public import J2.ThreeEightyNine.EightValues
import J2.ThreeEightyNine.Quartic.Weights

/-! # Excluding the four octuple roots in degree 387 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]}

open scoped Classical

theorem four (h : Board P Q R f J) (h0 : f.rootMultiplicity 0 = 1)
    (hm : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (ht : (group f 8).card = 4) : False := by
  obtain ⟨U,V,D,T,_,_,g,hT,_,h₁,h₂,_⟩ := h.outside hm
  obtain ⟨v,hv,hv₁,hv₂⟩ := g.values h0 hm hT h₁ h₂
  exact Quartic.moments g.toFace h0 hm ht (v:=v) (fun i hi => (hv i hi).1)
    (fun i hi => (hv i hi).2.2) hv₁ hv₂

end J2.ThreeEightyNine.Eights
