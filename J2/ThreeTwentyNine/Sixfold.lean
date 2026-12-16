module

public import J2.SeventeenLink.Quartics
public import J2.Path.SideOrbits

/-! # A single exterior sixfold root at slope four -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue SeventeenLink

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem sixfold (g : Routed P Q H z 2 3 81 27 57 21 3 1 6 2 17
    ⟨81,9,[(⟨81,27,4,1,9⟩,[6])]⟩) : False := by
  obtain ⟨_,_,hs⟩ := g.legs
  obtain ⟨L,l,F,s,ho,hl⟩ := hs.head.orbits
  have hh : 27 = 21+1*l := s.rise
  obtain rfl : l = 6 := by omega
  change PositiveSide P Q L 2 3 108 81 27 57 21 4 1 6 27 3 at s
  obtain ⟨U,V,P',Q',f,J,h,t,⟨r,hr,h₂⟩,hu⟩ := connect (d := 1) g.toBranch s g.centered rfl
    (by decide) (by decide) (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel)
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨w,hw,h₆⟩ := Cluster.realize s.col_ne ho (show 6 ∈ Opposite.masses F by simp [hl])
  obtain ⟨_,_,_,_,_,_,h',t',h₂',h₁₂⟩ := SeventeenLink.normalize h t hr h₂ hw
    (by rw [hu,h₆])
  exact h'.exclude t' h₂' h₁₂

end J2.ThreeTwentyNine
