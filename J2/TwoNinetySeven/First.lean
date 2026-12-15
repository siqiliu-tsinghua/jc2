module

public import J2.Eightfold.Link
public import J2.Path.Apply

/-! # Transferring the octuple residue through the side of slope eight -/

@[expose] public section
noncomputable section
namespace J2.TwoNinetySeven
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T R : Plane K} {f g M : Polynomial K} {J z w v : K}

theorem first (g : Routed P Q H z 2 3 81 18 33 12 3 1 3 2 8
    ⟨81,9,[(⟨81,18,8,1,9⟩,[6])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 18 = 12+1*l := s.rise
  have hl : l = 6 := by omega
  subst l
  exact Eightfold.exclude_link g.toBranch s g.centered (d := 5) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel))

end J2.TwoNinetySeven
