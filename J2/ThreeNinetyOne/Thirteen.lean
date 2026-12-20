module

public import J2.ThreeNinetyOne.Single
public import J2.OddAngle.Column

/-! # The isolated root of multiplicity thirteen at (260,390) -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track14 (g : Routed P Q H z 2 3 105 25 105 25 5 1 20 4 13 ⟨105,5,[]⟩) : False := by
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 6) rfl rfl
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 5) (by decide) (by decide +kernel)
  have hv := singleVanishing h hz hl (N := 256) (i := 21) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (OddAngle.thirteen h.toFace hz hv).1 rfl

end J2.ThreeNinetyOne
