module

public import J2.Eightfold.Link
public import J2.Path.Apply

/-! # The intermediate (9,2) side at degree 234 -/

@[expose] public section
noncomputable section
namespace J2.TwoThirtyFour
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem first (g : Routed P Q H z 2 3 60 18 33 12 3 1 3 2 8
    ⟨60,6,[(⟨60,18,9,2,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 18 = 12+2*l := s.rise
  have hl : l = 3 := by omega
  subst l
  exact Eightfold.exclude_link g.toBranch s g.centered (d := 3)
    (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel))

end J2.TwoThirtyFour
