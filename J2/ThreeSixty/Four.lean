module

public import J2.GD.Four45
public import J2.RatioMoment.Selected
public import J2.Path.SingleOrbit
public import J2.Cover.Full
public import J2.Path.Apply

/-! # The lone quadruple pole at slope 22/5 -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem four (g : Routed P Q H z 4 5 63 9 63 9 9 1 18 8 4 ⟨63,9,[]⟩) : False := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 2) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 10) rfl rfl
  have t := RatioMoment.of_data h hz hl (by decide) (by decide : 0 < 1) 1
    (by decide) (by decide) (by decide) (by decide)
  have hq := t.quiet_light (i := 22) (N := 200) (by decide) (by decide) hl
    (by decide) (by decide +kernel) (by decide : Nat.Coprime 22 5) rfl
    (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨A,B,T,x,s,hd,h₀,hdiv⟩ := t.read_of_quiet (i := 22) (N := 200)
    (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide : Nat.Coprime 22 5) rfl (d := 2) rfl (by decide)
    (w := 0) rfl (by decide) (by decide) hq
  exact GD.four_residue s (by norm_num [h.jn]) hd (by simpa using hdiv) h₀

end J2.ThreeSixty
