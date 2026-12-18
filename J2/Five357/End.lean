module

public import J2.Five357.Certificate
public import J2.Path.Witness

/-! # The quintuple case in degree 357

Quadratic inversion uses the two reverse centers counted with multiplicity.
The terminal slope 10/17 bounds the transformed degrees. Regularity at the
light point removes the poles after a second substitution, leaving a bracket
that factors into two cubics in the first variable.

Reading the first ten layers from the top gives a homogeneous system. Its
corner admits a place over 41. A weighted dilation makes a lower coefficient
survive reduction, while the checked equations at layers 8, 9 and 10 force all
lower coefficients to vanish. -/

@[expose] public section
namespace J2.Five357

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem branch (g : Branch P Q H z 21 7 17 15 6 3 1 3 2 5) : False := by
  obtain ⟨U,V,R,β,J,h⟩ := input g
  obtain ⟨_,_,_,_,_,_,f⟩ := h.frame
  obtain ⟨_,_,t⟩ := f.raw.normalize
  obtain ⟨_,_,_,r⟩ := t.actual.reduce
  exact r.contradiction

theorem exclude (g : Routed P Q H z 7 17 15 6 15 6 3 1 3 2 5 ⟨15,3,[]⟩) : False :=
  branch g.toBranch

end J2.Five357
