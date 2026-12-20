module

public import J2.ThreeNinetyEight.Table
public import J2.CommonRow.InnerBox
import J2.Eight360.Box

/-! # The 27-row inner face of the 7/2 side -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track35 (g : Routed P Q H z 2 3 99 33 78 27 3 1 3 2 8 ⟨99,33,[(⟨99,33,7,2,33⟩,[3])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,t⟩ := legs.head.realize
  have hr : 33 = 27+2*l := t.rise
  obtain rfl : l = 3 := by omega
  change PositiveSide P Q T 2 3 132 99 33 78 27 7 2 3 33 5 at t
  obtain ⟨hp,hl⟩ := Cover.positive_zero g.toBranch
  obtain ⟨U,V,J,h,hU,hV⟩ := CommonRow.branch_box (a := 1) (q := 1) (i := 143)
    g.toBranch t (by
      rw [GD.unit_order g.col_ne] at hp hl
      exact ⟨0,by rw [show (col H).rootMultiplicity 0 = 1 by omega]; decide⟩)
    rfl rfl rfl (by decide) rfl rfl (by decide) rfl (by decide)
    (by intro j h₁ h₂ h₃; omega)
  obtain ⟨L,κ,ho,hz⟩ := g.toBranch.positions
  have hc := g.toBranch.corners ho hz
  rw [show (Sieve.Edge.mk 78 27 3 1 3 2 8).corners 2 3 =
      [(0,[8,8,1,1,1,1,1,1,1,1,1,1]),(0,[8,8,8,1,1])] by decide +kernel,
    List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at hc
  exact Octuple.classify_by h.monic.ne_zero (g.toBranch.column_positions ho)
    (by omega) (hc.imp And.right And.right) (Eight360.pair_box h hU hV)
    (fun t => Octuple.exclude_box h t hU hV)

end J2.ThreeNinetyEight
