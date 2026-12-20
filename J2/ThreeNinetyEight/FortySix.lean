module

public import J2.ThreeNinetyEight.Table
public import J2.ThreeNinetyEight.EightThird

/-! # The three configurations with an additional triple root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

open scoped Classical

theorem track46 (g : Routed P Q H z 2 3 99 33 96 33 3 1 3 2 8 ⟨96,3,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,t⟩ := Extra.input g
  obtain ⟨h0,hm,hc⟩ := Extra.cases g.toBranch
  rcases hc with h|h|h
  · exact t.two hm h
  · exact t.three h0 hm h
  exact t.four h0 hm h

end J2.ThreeNinetyEight
