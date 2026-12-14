module

public import J2.DoubleTests.Chart
public import J2.DoubleTests.Exclude

/-! # Double roots at covering orders five and two in degree 273 -/

@[expose] public section
noncomputable section
namespace J2.TwoSeventyThree
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R G : Plane K} {f : Polynomial K} {z J v : K} {i j l : ℕ}
open DoubleTests

theorem fifth (g : Routed P Q H z 2 3 65 26 65 26 13 5 13 8 2 ⟨65,13,[]⟩) : False := by
  have r := roots g.toBranch (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,t,_,_,hw⟩ := chart g.toBranch (γ := 18) rfl rfl (A := 2) (by decide)
    (τ := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    (q := 2) rfl (by decide) rfl (by decide +kernel) r.zero
  apply r.exclude t.toFace rfl (by decide) (by decide) (by decide) (l := 8)
    (by decide) (by decide +kernel) (a := 19) (b := 3) (by decide) (.inl rfl)
    rfl rfl (i := 19) rfl (N := 128) (by decide) (by decide) (by decide)
  intro j hj
  exact wide t.table t.source (by decide) (by decide) (by decide) (by decide)
    rfl (H := 195) rfl hw (by decide) (by omega) _

theorem seventh (g : Routed P Q H z 2 3 70 21 70 21 7 2 7 5 2 ⟨70,7,[]⟩) : False := by
  have r := roots g.toBranch (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,t,_,_,hw⟩ := chart g.toBranch (γ := 9) rfl rfl (A := 1) (by decide)
    (τ := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (q := 3) rfl (by decide) rfl (by decide +kernel) r.zero
  apply r.exclude t.toFace rfl (by decide) (by decide) (by decide) (l := 7)
    (by decide) (by decide +kernel) (a := 10) (b := 3) (by decide) (.inl rfl)
    rfl rfl (i := 10) rfl (N := 128) (by decide) (by decide) (by decide)
  intro j hj
  exact wide t.table t.source (by decide) (by decide) (by decide) (by decide)
    rfl (H := 42) rfl hw (by decide) (by omega) _

end J2.TwoSeventyThree
