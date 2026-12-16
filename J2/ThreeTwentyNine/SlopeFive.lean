module

public import J2.SeventeenLink.Read
public import J2.LongSeventeen.Flat

/-! # The seventeenfold root behind the integral side of slope five -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue SeventeenLink

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem slopeFive (g : Routed P Q H z 2 3 81 27 66 24 3 1 6 2 17
    ⟨81,27,[(⟨81,27,5,1,27⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hs⟩ := g.legs
  obtain ⟨L,l,s⟩ := hs.head.realize
  have hh : 27 = 24+1*l := s.rise
  obtain rfl : l = 3 := by omega
  change PositiveSide P Q L 2 3 108 81 27 66 24 5 1 3 54 4 at s
  obtain ⟨U,V,P',Q',f,J,h,t,h₂,_⟩ := connect (d := 2) g.toBranch s g.centered rfl
    (by decide) (by decide) (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel)
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨M,ht⟩ := Marked.table t
  obtain ⟨_,_,_,a⟩ := t.site
  apply LongSeventeen.exclude_zero t a h₂ ht
  · exact Marked.zero t ht (by decide) (h.read (k := 61) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide))
  · exact Marked.zero t ht (by decide) (h.read (k := 59) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide))
  · exact Marked.zero t ht (by decide) (h.read (k := 66) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide))

end J2.ThreeTwentyNine
