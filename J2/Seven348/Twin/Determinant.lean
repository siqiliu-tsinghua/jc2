module

public import J2.Seven348.Twin.Clearing

/-! # The degree obstruction for two sevenfold sites -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Twin
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {f : K[X]} {J : K}

/-- The reciprocal bound is four, whereas the two sites force a factor
of degree eight in a nonzero determinant. -/
theorem capped (h : Twin P Q R f J) (hp : Bound (axis 0) P 8) (hq : Bound (axis 0) Q 12) : False := by
  obtain ⟨M,t⟩ := h.factors
  obtain ⟨B,D,E,v⟩ := t.expansion hp hq
  have hd := v.det
  rw [show ({1,0} : Finset K).card = 2 by simp] at hd
  omega

end J2.Seven348.Twin
