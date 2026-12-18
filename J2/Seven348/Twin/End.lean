module

public import J2.Seven348.Twin.Determinant
public import J2.Seven348.Common.Cap

/-! # Exclusion of the two sevenfold configuration in degree 348 -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Twin
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {f : K[X]} {J : K}

theorem impossible (h : Twin P Q R f J) : False := by
  obtain ⟨U,V,W,t,hp,hq⟩ := Common.twin_cap h
  exact t.capped hp hq

end J2.Seven348.Twin
