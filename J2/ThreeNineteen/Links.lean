module

public import J2.Path.Apply
public import J2.Eightfold.Link

/-! # Two light intermediate sides carrying the eightfold pole -/

@[expose] public section
noncomputable section
namespace J2.ThreeNineteen
open Polynomial Residue Eightfold

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem sixth (g : Routed P Q H z 2 3 90 15 24 9 3 1 3 2 8
    ⟨90,15,[(⟨90,15,11,1,15⟩,[6])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 15 = 9+1*l := s.rise
  have hl : l = 6 := by omega
  subst l
  exact exclude_link g.toBranch s g.centered (d := 8) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem fifteenth (g : Routed P Q H z 2 3 84 21 42 15 3 1 3 2 8
    ⟨84,21,[(⟨84,21,7,1,21⟩,[6])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 21 = 15+1*l := s.rise
  have hl : l = 6 := by omega
  subst l
  exact exclude_link g.toBranch s g.centered (d := 4) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (mark g.toBranch (by decide) (by decide) (by decide +kernel))

end J2.ThreeNineteen
