module

public import J2.ThreeNinetyEight.Table
import J2.Path.SideOrbits
import J2.CommonRow.InnerMoment
import J2.TwoFiftyTwo.Seventeen.Input
import J2.SeventeenPair.Connect
import J2.Cluster.Parent

/-! # The exterior orbit of multiplicity six in the twenty-sixth route -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track26 (g : Routed P Q H z 2 3 99 33 57 21 3 1 6 2 17 ⟨99,33,[(⟨99,33,7,2,33⟩,[6])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,L,t,hu,hl⟩ := legs.head.orbits
  have hr : 33 = 21+2*l := t.rise
  obtain rfl : l = 6 := by omega
  change PositiveSide P Q T 2 3 132 99 33 57 21 7 2 6 33 5 at t
  obtain ⟨U,V,J,A,W,h,ht⟩ := CommonRow.branch_join (a := 1) (q := 1) (i := 154)
    g.toBranch t (by
      exact ⟨z^3,by rw [g.toBranch.col_order]; decide⟩)
    rfl rfl rfl (by decide) rfl rfl (by decide) rfl (by decide)
    (by intro j h₁ h₂ h₃; omega)
  have hm := TwoFiftyTwo.seventeen_mark g.toBranch (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) h
  obtain ⟨w,hw,h₆⟩ := Cluster.realize t.col_ne hu (show 6 ∈ Opposite.masses L by simp [hl])
  refine SeventeenPair.exclude ht hm (neg_ne_zero.mpr (pow_ne_zero 3 g.root_ne)) ?_ hw
    (by rw [GD.unit_order t.col_ne,h₆]) ?_
  · rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
      eval_add,eval_X,eval_C,neg_add_cancel]
    obtain ⟨S,hS⟩ := h.clock
    have he := hS.no_resonance 0
    have hf := g.col_zero
    rw [GD.unit_order g.col_ne] at he ⊢
    omega
  rw [hu.order (neg_ne_zero.mpr hw),neg_sq,← hu.order hw,GD.unit_order t.col_ne,h₆]

end J2.ThreeNinetyEight
