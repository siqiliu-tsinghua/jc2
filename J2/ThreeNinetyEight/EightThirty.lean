module

public import J2.ThreeNinetyEight.EightSeparate
public import J2.ThreeNinetyEight.Seventeen
import J2.Eight360.Direct
import J2.Path.SideOrbits

/-! # The eightfold branches at height thirty inside the 4/1 side -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track41 (g : Routed P Q H z 2 3 99 33 87 30 3 1 3 2 8 ⟨99,33,[(⟨99,33,4,1,33⟩,[3])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,L,t,hu,hl⟩ := legs.head.orbits
  have hr : 33 = 30+1*l := t.rise
  obtain rfl : l = 3 := by omega
  change PositiveSide P Q T 2 3 132 99 33 87 30 4 1 3 33 3 at t
  obtain ⟨hp,hl'⟩ := Cover.positive_zero g.toBranch
  obtain ⟨U,V,J,A,W,h,ht⟩ := CommonRow.branch_join (a := 1) (q := 0) (i := 143)
    g.toBranch t (by
      rw [GD.unit_order g.col_ne] at hp hl'
      exact ⟨0,by rw [show (col H).rootMultiplicity 0 = 1 by omega]; decide⟩)
    rfl rfl rfl (by decide) rfl rfl (by decide) rfl (by decide)
    (by intro j h₁ h₂ h₃; omega)
  have ho := order_le_three hu (by rw [hl]; simp)
  obtain ⟨F,κ,hF,hz⟩ := g.toBranch.positions
  have hc := g.toBranch.corners hF hz
  rw [show (Sieve.Edge.mk 87 30 3 1 3 2 8).corners 2 3 =
      [(0,[8,8,1,1,1,1,1,1,1,1,1,1,1,1,1]),(0,[8,8,8,1,1,1,1,1])] by decide +kernel,
    List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at hc
  refine Eight360.classify h.monic.ne_zero (g.toBranch.column_positions hF) (by omega)
    (hc.imp And.right And.right) ?_ ?_
  · intro x w hne hx hw hr
    refine separate_pair h (by decide) hne hx hw hr ?_
    intro j hj
    have hm := ht.moment ho (by decide) (N := 400) (M := 30) (i := 4) (j := j)
      (k := 4+j+31) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact hm.unramify ht.vp (by decide) (by decide)
      (by rw [h.first]; exact h.monic.pow _) (by rw [h.first,natDegree_pow,h.degree])
  intro x w u s
  exact Eight351.exclude_box h s
    (ht.first.axis_bound ht.vp (by decide : 1*(2*33) = 1*(2*30)+1*6) ht.left)
    (ht.second.axis_bound ht.vp (by decide : 1*(3*33) = 1*(3*30)+1*9) ht.right)

end J2.ThreeNinetyEight
