module

public import J2.DoubleTests.Exclude
public import J2.DoubleTests.Probe
public import J2.Poles.DataLevel

/-! # Three moment tests exclude the double roots in the height-eleven column -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixtyNine
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem ninth (g : Routed P Q H z 2 3 110 11 110 11 11 1 11 10 2 ⟨110,11,[]⟩) : False := by
  have r := DoubleTests.roots g.toBranch (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,t,_,_⟩ := Cover.full g.toBranch (γ := 12) rfl rfl
  have hh := r.zero
  obtain ⟨_,_,_,h⟩ := t.reduce_level (by decide : 0 < 1) (by decide) rfl (by decide)
    (by omega) (by omega) (by intro i hi hi'; omega)
  apply r.exclude h.toFace rfl (by decide) (by decide) (by decide) (l := 3)
    (by decide) (by decide +kernel) (a := 5) (b := 1) (by decide) (.inr ⟨rfl,rfl,rfl⟩)
    rfl rfl (i := 15) rfl (N := 128) (by decide) (by decide) (by decide)
  intro j hj
  exact DoubleTests.low h.table h.source (by decide) (by decide) (by decide) (by decide)
    (L := 0) rfl (H := 0) rfl (by omega) _

end J2.ThreeSixtyNine
