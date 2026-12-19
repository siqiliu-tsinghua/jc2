module

public import J2.ThreeEightyFour.Table
import J2.TwoTwentyFour.Eighth
import J2.Residue.SideSeries

/-! # The fifth residue of the triple clusters below the side of slope nine -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

theorem track9 (g : Routed P Q H z 3 4 80 16 44 12 4 1 4 3 3 ⟨80,8,[(⟨80,16,9,1,8⟩,[4])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 16 = 12+1*l := s.rise
  obtain rfl : l = 4 := by omega
  change PositiveSide P Q L 3 4 96 80 16 44 12 9 1 4 64 8 at s
  obtain ⟨T,t⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨_,_,_,_,_,hf,hp,hb,hv⟩ := side_series g.toBranch s t (t.only_center g.centered (by decide))
    (a := 5) (by decide) (.inl (by decide)) (d := 5) (by decide) rfl rfl
    (e := 73) rfl (i := 70) (by decide) (j := 5) rfl (N := 40) (by decide)
    (by decide) (by decide) (by intro y hy; constructor <;> omega)
  exact TwoTwentyFour.eighth_local g.toBranch hf hp hb hv

end J2.ThreeEightyFour
