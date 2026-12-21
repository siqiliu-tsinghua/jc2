module

public import J2.BaseChange
public import J2.Degree404
public import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Degree 404 over any field of characteristic zero -/

@[expose] public section
namespace J2

/-- Apply the algebraically closed case over an algebraic closure and descend. -/
theorem jc2_le_404_field (K : Type*) [Field K] [CharZero K] : JC₂ 404 K :=
  JC₂.of_extension (AlgebraicClosure K) (jc2_le_404 _)

theorem jc2_le_404_complex : JC₂ 404 ℂ := jc2_le_404_field ℂ

end J2
