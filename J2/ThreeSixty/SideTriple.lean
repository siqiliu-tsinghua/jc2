module

public import J2.Path.SideSeries
public import J2.Path.Covered
public import J2.Path.Apply
public import J2.TwoEightyEight.Triple

/-! # Passing the 77th outer coefficient to a triple point on a threefold cover -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem sideTriple (g : Routed P Q H z 2 3 96 24 40 16 8 3 8 5 3 ⟨96,24,[(⟨96,24,7,1,24⟩,[8])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 24 = 16+1*l := s.rise
  obtain rfl : l = 8 := by omega
  change PositiveSide P Q L 2 3 120 96 24 40 16 7 1 8 72 6 at s
  obtain ⟨U,V,J,h,hp,hq,hz⟩ := s.next_zero_character g.toBranch g.centered (d := 13) (t := 4)
    (i := 77) (e := 79) (j := 10) (N := 48) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inl (by decide)) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  obtain ⟨x,hx,hv⟩ := g.toBranch.covered_zero h hp hq hz (l := 1) (by decide)
    (by decide +kernel) (by decide) (by decide) (by decide) (a := 2) (by decide) (by decide)
  exact TwoEightyEight.triple h hx hv

end J2.ThreeSixty
