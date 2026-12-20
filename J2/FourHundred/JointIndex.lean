module

public import J2.FourHundred.Table
public import J2.CommonRow.JointIndex
import J2.UnitGap.Input

/-! # Incompatible denominators on the two successive faces -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track11 (g : Routed P Q H z 3 5 64 16 36 12 4 1 12 3 9 ⟨64,8,[(⟨64,16,7,1,8⟩,[4])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,x,t,_,hx⟩ := UnitGap.point legs.head (i := 4) (by decide)
  have hr : 16 = 12+1*l := t.rise
  obtain rfl : l = 4 := by omega
  change PositiveSide P Q T 3 5 80 64 16 36 12 7 1 4 48 6 at t
  obtain ⟨i,j,he,hi,hj,hn⟩ := CommonRow.joint_index g.toBranch t hx (a := 3)
    rfl rfl (by decide) (by decide +kernel)
  omega

end J2.FourHundred
