module

public import J2.ThreeNinetyEight.Table
public import J2.CommonRow.SideIndex
import J2.UnitGap.Input

/-! # Testing outer multiplicities against the crossing index -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track10 (g : Routed P Q H z 2 3 108 24 28 8 4 1 4 3 7 ⟨108,12,[(⟨108,24,5,1,12⟩,[16])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,x,t,_,hx⟩ := UnitGap.point legs.head (i := 16) (by decide)
  have hr : 24 = 8+1*l := t.rise
  obtain rfl : l = 16 := by omega
  change PositiveSide P Q T 2 3 132 108 24 28 8 5 1 16 12 4 at t
  obtain ⟨ha,hb⟩ := Cover.positive_zero g.toBranch
  rw [GD.unit_order g.col_ne] at ha hb
  obtain ⟨i,he,hh⟩ := CommonRow.side_index g.toBranch t hx (a := 1) (by decide)
    (by omega) rfl rfl rfl (by decide) 1
  obtain rfl : i = 51 := by omega
  exact absurd hh (by decide +kernel)

theorem track15 (g : Routed P Q H z 2 3 99 33 33 12 3 1 3 2 8 ⟨99,33,[(⟨99,33,22,7,33⟩,[3])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,x,t,_,hx⟩ := UnitGap.point legs.head (i := 3) (by decide)
  have hr : 33 = 12+7*l := t.rise
  obtain rfl : l = 3 := by omega
  change PositiveSide P Q T 2 3 132 99 33 33 12 22 7 3 33 15 at t
  obtain ⟨ha,hb⟩ := Cover.positive_zero g.toBranch
  rw [GD.unit_order g.col_ne] at ha hb
  obtain ⟨i,he,hh⟩ := CommonRow.side_index g.toBranch t hx (a := 1) (by decide)
    (by omega) rfl rfl rfl (by decide) 1
  obtain rfl : i = 143 := by omega
  exact absurd hh (by decide +kernel)

theorem track20 (g : Routed P Q H z 2 3 99 33 42 15 3 1 3 2 8 ⟨99,33,[(⟨99,33,19,6,33⟩,[3])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,x,t,_,hx⟩ := UnitGap.point legs.head (i := 3) (by decide)
  have hr : 33 = 15+6*l := t.rise
  obtain rfl : l = 3 := by omega
  change PositiveSide P Q T 2 3 132 99 33 42 15 19 6 3 33 13 at t
  obtain ⟨ha,hb⟩ := Cover.positive_zero g.toBranch
  rw [GD.unit_order g.col_ne] at ha hb
  obtain ⟨i,he,hh⟩ := CommonRow.side_index g.toBranch t hx (a := 1) (by decide)
    (by omega) rfl rfl rfl (by decide) 1
  obtain rfl : i = 143 := by omega
  exact absurd hh (by decide +kernel)

end J2.ThreeNinetyEight
