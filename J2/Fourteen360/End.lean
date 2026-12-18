module

public import J2.Fourteen360.Two
public import J2.Fourteen360.Certificate

/-! # Both fourteenfold paths at degree 360

* `two` uses the odd correction of an approximate square to interpolate at
  the seven pairs of simple points.
* `three` first transports the sevenfold child through quadratic inversion.
  The terminal polynomials have vertical degrees six and ten. Their source
  lies in a single column through layer eight. The opposite light point
  bounds the centered coefficients of the sextic, and the two quadratic
  poles supply a double factor in its centered cubic coefficient.
  The nine angular choices specialize to a fixed corner over 61. Eight
  layers of the resulting equations contradict weighted normalization.
-/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem three (h : Routed P Q H z 3 5 56 16 56 16 4 1 8 3 14 ⟨56,8,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,g⟩ := raw h
  obtain ⟨_,_,_,_,_,t⟩ := g.actual.reduce
  exact t.contradiction

end J2.Fourteen360
