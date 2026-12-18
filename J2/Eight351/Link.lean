module

public import J2.Eightfold.Link
public import J2.Path.Apply

/-! # The octuple residue after the intermediate side of slope 19/5 -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R Z : Plane K} {f M : K[X]} {J z r : K}

theorem intermediate (g : Routed P Q H z 2 3 90 27 33 12 3 1 3 2 8
    ⟨90,9,[(⟨90,27,19,5,9⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 27 = 12+5*l := s.rise
  have hl : l = 3 := by omega
  subst l
  exact Eightfold.exclude_link g.toBranch s g.centered (d := 4) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel))

end J2.Eight351
