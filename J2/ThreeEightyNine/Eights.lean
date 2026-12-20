module

public import J2.ThreeEightyNine.EightPair
import J2.ThreeEightyNine.EightFour
import J2.ThreeEightyNine.FiveEnd
import J2.ThreeEightyNine.TwoFour
import J2.ThreeEightyNine.TwoThree
import J2.ThreeEightyNine.EightCapacity
public import J2.Path.Crossing

/-! # Eliminating the branch with eightfold points in degree 387 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

open scoped Classical

theorem track5 (g : Routed P Q H z 2 3 96 33 96 33 3 1 3 2 8 ⟨96,3,[]⟩) : False := by
  obtain ⟨U,V,W,f,J,h,h0,hm,hc⟩ := Eights.cases g.toBranch
  have hb : Eights.Board U V W f J := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (group f 8).card by omega)
    exact ⟨h,a,(mem_group (by decide : 0 < 8)).mp ha⟩
  rcases hc with ht|ht|ht
  · exact Eights.pair h hm ht
  · obtain ⟨A,B,D,T,p,n,hs⟩ := hb.three h0 hm ht
    rcases hs.cases with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
    · exact hs.no_two_three
    · exact hs.no_two_four
    · exact hs.no_orbit_five
  exact Eights.four hb h0 hm ht

end J2.ThreeEightyNine
