module

public import J2.SeventeenLink.Weight
public import J2.Path.SideOrbits

/-! # Two secondary triples cannot supply the third moment -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue SeventeenLink

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem slopeFour (g : Routed P Q H z 2 3 81 27 57 21 3 1 6 2 17
    ⟨81,9,[(⟨81,27,4,1,9⟩,[3, 3])]⟩) : False := by
  obtain ⟨_,_,hs⟩ := g.legs
  obtain ⟨L,l,F,s,ho,hl⟩ := hs.head.orbits
  have hh : 27 = 21+1*l := s.rise
  obtain rfl : l = 6 := by omega
  change PositiveSide P Q L 2 3 108 81 27 57 21 4 1 6 27 3 at s
  obtain ⟨U,V,P',Q',f,J,h,t,_,hu⟩ := connect (d := 1) g.toBranch s g.centered rfl
    (by decide) (by decide) (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel)
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨w,hw,hr⟩ := h.large t
  rw [hu,← GD.unit_order s.col_ne,ho.order hw,pow_one] at hr
  have hm := (Opposite.masses_mem F).mpr ⟨w,(GD.root_mem ho.ne).mpr (by omega),rfl⟩
  simp [hl] at hm
  omega

end J2.ThreeTwentyNine
