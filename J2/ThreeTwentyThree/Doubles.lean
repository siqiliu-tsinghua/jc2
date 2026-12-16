module

public import J2.DoubleTests.Exclude
public import J2.DoubleTests.Probe
public import J2.Poles.DataLevel

/-! # Two cubic moment tests at terminal width two -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyThree
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem fiveDoubles (g : Routed P Q H z 3 5 48 16 48 16 16 5 16 11 2 ⟨48,16,[]⟩) : False := by
  have r := DoubleTests.roots g.toBranch (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,t,_,_⟩ := Cover.full g.toBranch (γ := 21) rfl rfl
  have hh := r.zero
  obtain ⟨_,_,_,h⟩ := t.reduce_level (by decide : 0 < 1) (by decide) rfl (by decide)
    (by omega) (by omega) (by intro i hi hi'; omega)
  apply r.exclude_depth h.toFace rfl (by decide) (by decide) (by decide) (l := 5)
    (by decide) (by decide +kernel) (a := 39) (b := 5) (by decide) (.inl rfl)
    rfl (d := 2) rfl (by decide) (i := 39) rfl (N := 180) (by decide) (by decide) (by decide)
  intro j hj
  exact DoubleTests.low h.table h.source (by decide) (by decide) (by decide) (by decide)
    (L := 0) rfl (H := 0) rfl (by omega) _

theorem doubles (g : Routed P Q H z 3 5 56 8 56 8 8 1 8 7 2 ⟨56,8,[]⟩) : False := by
  have r := DoubleTests.roots g.toBranch (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,t,_,_⟩ := Cover.full g.toBranch (γ := 9) rfl rfl
  have hh := r.zero
  obtain ⟨_,_,_,h⟩ := t.reduce_level (by decide : 0 < 1) (by decide) rfl (by decide)
    (by omega) (by omega) (by intro i hi hi'; omega)
  apply r.exclude_depth h.toFace rfl (by decide) (by decide) (by decide) (l := 2)
    (by decide) (by decide +kernel) (a := 19) (b := 5) (by decide) (.inl rfl)
    rfl (d := 2) rfl (by decide) (i := 19) rfl (N := 180) (by decide) (by decide) (by decide)
  intro j hj
  exact DoubleTests.low h.table h.source (by decide) (by decide) (by decide) (by decide)
    (L := 0) rfl (H := 0) rfl (by omega) _

end J2.ThreeTwentyThree
