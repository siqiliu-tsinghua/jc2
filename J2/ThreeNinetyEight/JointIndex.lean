module

public import J2.ThreeNinetyEight.Table
public import J2.CommonRow.JointIndex
import J2.UnitGap.Input

/-! # Incompatible denominators on the two successive faces -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track38 (g : Routed P Q H z 2 3 99 33 84 30 3 1 6 2 26 ⟨99,33,[(⟨99,33,5,1,33⟩,[3])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,x,t,_,hx⟩ := UnitGap.point legs.head (i := 3) (by decide)
  have hr : 33 = 30+1*l := t.rise
  obtain rfl : l = 3 := by omega
  change PositiveSide P Q T 2 3 132 99 33 84 30 5 1 3 66 4 at t
  obtain ⟨i,j,he,hi,hj,hn⟩ := CommonRow.joint_index g.toBranch t hx (a := 2)
    rfl rfl (by decide) (by decide +kernel)
  omega

end J2.ThreeNinetyEight
