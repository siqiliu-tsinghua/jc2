module

public import J2.Five360.Angular
public import J2.Five360.Read
public import J2.Five360.Cancel45

/-! # Two gaps exclude the quintuple pole for degrees 288 and 360 -/

@[expose] public section
noncomputable section
namespace J2.Five360
open Polynomial Residue Poles
open scoped Classical

theorem test : Test := by
  intro E _ _ F G U hf hg h hh hs h₃ h₆
  apply Cert.exclude _ (Cert.gaps hf hg h hh hs h₃ h₆)
  change Check.value (Cert.point F) (Cert.label 10) ≠ 0
  rw [Cert.value_label h.f0 hf,← hf,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr (Good.ne_zero h.f0)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem exclude (g : Branch P Q H z 72 4 5 63 9 9 1 18 8 5) : False :=
  angular g test

end J2.Five360
