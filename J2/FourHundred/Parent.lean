module

public import J2.FourHundred.Table
public import J2.CommonRow.SideIndex
import J2.UnitGap.Input

/-! # Testing outer multiplicities against the crossing index -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track6 (g : Routed P Q H z 4 5 64 16 28 8 4 1 4 3 5 ⟨64,16,[(⟨64,16,9,2,16⟩,[4])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,x,t,_,hx⟩ := UnitGap.point legs.head (i := 4) (by decide)
  have hr : 16 = 8+2*l := t.rise
  obtain rfl : l = 4 := by omega
  change PositiveSide P Q T 4 5 80 64 16 28 8 9 2 4 16 7 at t
  obtain ⟨ha,hb⟩ := Cover.positive_zero g.toBranch
  rw [GD.unit_order g.col_ne] at ha hb
  obtain ⟨i,he,hh⟩ := CommonRow.side_index g.toBranch t hx (a := 1) (by decide)
    (by omega) rfl rfl rfl (by decide) 1
  obtain rfl : i = 132 := by omega
  exact absurd hh (by decide +kernel)

end J2.FourHundred
