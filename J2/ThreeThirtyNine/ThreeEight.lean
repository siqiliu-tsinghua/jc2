module

public import J2.RatioMoment.Selected
public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.GD.LinearResidue

/-! # The 37th row of the triple root of ratio three to eight -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyNine
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem three_eight (g : Routed P Q H z 3 8 35 7 35 7 7 1 14 6 3 ⟨35,7,[]⟩) : False := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 2) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 8) rfl rfl
  have t := RatioMoment.of_data h hz hl (by decide) (by decide : 0 < 2) 1
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨A,B,T,x,s,hd,h₀,hdiv⟩ := t.read (i := 37) (N := 256)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 37 8) rfl (d := 1) rfl (by decide)
    (w := 1) rfl (by decide) (by decide) (by decide +kernel)
  exact GD.linear_residue (q := 4) (d := 1) (w := 1) (p := 1) (j := 2) (e := 2)
    s.da s.db s.first s.second s.eqn (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by decide) rfl (by decide) rfl hd hdiv h₀

end J2.ThreeThirtyNine
