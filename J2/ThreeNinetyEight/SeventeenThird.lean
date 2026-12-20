module

public import J2.ThreeNinetyEight.SeventeenMoments
public import J2.ThreeNinetyEight.Table
import J2.Path.SideOrders

/-! # The nonzero cubic moment lies below the contribution of an exterior sixfold root -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track32 (g : Routed P Q H z 2 3 99 33 75 27 3 1 6 2 17 ⟨99,33,[(⟨99,33,4,1,33⟩,[6])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,t⟩ := legs.head.realize
  have hr : 33 = 27+1*l := t.rise
  obtain rfl : l = 6 := by omega
  change PositiveSide P Q T 2 3 132 99 33 75 27 4 1 6 33 3 at t
  obtain ⟨U,V,J,A,W,h,ht⟩ := CommonRow.branch_join (a := 1) (q := 0) (i := 154)
    g.toBranch t (by
      exact ⟨z^3,by rw [g.toBranch.col_order]; decide⟩)
    rfl rfl rfl (by decide) rfl rfl (by decide) rfl (by decide)
    (by intro j h₁ h₂ h₃; omega)
  have ho (x : K) (hx : x ≠ 0) : (GD.unitLeading (col T)).rootMultiplicity x ≤ 6 := by
    rw [GD.unit_order t.col_ne]
    exact t.col_order_le hx
  have hm := TwoFiftyTwo.seventeen_mark g.toBranch (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) h
  have hr (j : ℕ) (hj : j ≤ 3) : AtIndex U (y K^j*V) 54 100 7 0 := by
    have hv := ht.moment ho (by decide) (i := 7) (j := j) (N := 600) (M := 100)
      (k := j+35) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨B,S,hs,_,he⟩ := hv.unramify ht.vp (by decide) (by decide)
      (by rw [h.first]; exact h.monic.pow _) (by rw [h.first,natDegree_pow,h.degree])
    exact ⟨B,S,hs,he⟩
  obtain ⟨B,R,hw,he⟩ := MomentOrder.centered_test (by decide : 0 < 54) (by decide : 0 < 100)
    (by rw [h.first]; exact h.monic.pow _) (by rw [h.first,natDegree_pow,h.degree]) hr (z^3)
  have hd : (border (center (z^3) U)).natDegree = 54 := by
    rw [hm.first,natDegree_pow,hm.degree]
  have hu : (border (center (z^3) U)).Monic := by rw [hm.first]; exact hm.monic.pow _
  have hb := hw.border_of_degree (by decide) hu hd (one_ne_zero (α := K)) (by simp)
  obtain ⟨D,S,hs,hd'⟩ := prepared hu hd (by decide) (by decide : 0 < 100) (center (z^3) V)
  obtain ⟨M,t⟩ := hm.values hs hd'
  obtain ⟨_,_,_,a⟩ := hm.site
  exact (t.nonzero a).2 (((t 7 (by decide) 3).unique (hm.value hw hb (by decide)) (by decide)).trans he)

end J2.ThreeNinetyEight
