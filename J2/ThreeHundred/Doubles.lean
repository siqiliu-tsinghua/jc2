module

public import J2.DoubleTests.Exclude
public import J2.DoubleTests.Probe
public import J2.Poles.DataLevel

/-! # Eight interpolation tests for the orbit of double roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeHundred
open Polynomial Poles Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem thirtySecond (g : Routed P Q H z 2 3 75 25 75 25 25 8 25 17 2 ⟨75,25,[]⟩) : False := by
  have r := DoubleTests.roots g.toBranch (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,t,_,_⟩ := Cover.full g.toBranch (γ := 33) rfl rfl
  have hh := r.zero
  obtain ⟨_,_,_,h⟩ := t.reduce_level (by decide : 0 < 1) (by decide) rfl (by decide)
    (by omega) (by omega) (by intro i hi hi'; omega)
  apply r.exclude h.toFace rfl (by decide) (by decide) (by decide) (l := 8)
    (by decide) (by decide +kernel) (a := 12) (b := 1) (by decide) (.inr ⟨rfl,rfl,rfl⟩)
    rfl rfl (i := 36) rfl (N := 180) (by decide) (by decide) (by decide)
  intro j hj
  exact DoubleTests.low h.table h.source (by decide) (by decide) (by decide) (by decide)
    (L := 0) rfl (H := 0) rfl (by omega) _

end J2.ThreeHundred
