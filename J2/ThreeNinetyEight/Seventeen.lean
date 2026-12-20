module

public import J2.ThreeNinetyEight.Table
public import J2.ThreeNinetyEight.SeventeenMoments
import J2.Path.SideOrbits
import J2.TallSeventeen.End
import J2.Seventeen360.End
import J2.LongSeventeen.Flat

/-! # Seventeenfold branches under the threefold exterior orbits -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

omit [IsAlgClosed K] in
theorem order_le_three {v B : ℕ} {L : K[X]} (h : Orbits f L v B)
    (hl : ∀ l ∈ Opposite.masses L, l ≤ 3) (x : K) (hx : x ≠ 0) :
    f.rootMultiplicity x ≤ 3 := by
  rw [h.order hx]
  by_contra! hd
  have hh := (Opposite.masses_mem L).mpr ⟨x^v,(GD.root_mem h.ne).mpr (by omega),rfl⟩
  exact (hl _ hh).not_gt hd

theorem track25 (g : Routed P Q H z 2 3 99 33 57 21 3 1 6 2 17 ⟨99,33,[(⟨99,33,7,2,33⟩,[3, 3])]⟩) : False := by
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
  have ho := order_le_three hu (by rw [hl]; simp)
  have hm := TwoFiftyTwo.seventeen_mark g.toBranch (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) h
  obtain ⟨M,r,h₂,h₁,h₄⟩ := InnerSeventeen.flat ht ho (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide) h hm
  obtain ⟨_,_,_,a⟩ := hm.site
  exact hm.exclude_zero a r h₂ h₁ h₄

theorem track28 (g : Routed P Q H z 2 3 99 33 66 24 3 1 6 2 17 ⟨99,33,[(⟨99,33,11,3,33⟩,[3])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,L,t,hu,hl⟩ := legs.head.orbits
  have hr : 33 = 24+3*l := t.rise
  obtain rfl : l = 3 := by omega
  change PositiveSide P Q T 2 3 132 99 33 66 24 11 3 3 66 8 at t
  obtain ⟨U,V,J,A,W,h,ht⟩ := CommonRow.branch_join (a := 2) (q := 1) (i := 308)
    g.toBranch t (by
      exact ⟨z^3,by rw [g.toBranch.col_order]; decide⟩)
    rfl rfl rfl (by decide) rfl rfl (by decide) rfl (by decide)
    (by intro j h₁ h₂ h₃; omega)
  have ho := order_le_three hu (by rw [hl]; simp)
  have hm := TwoFiftyTwo.seventeen_mark g.toBranch (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) h
  obtain ⟨M,r,h₂,h₁,h₄⟩ := InnerSeventeen.flat ht ho (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide) h hm
  obtain ⟨_,_,_,a⟩ := hm.site
  refine LongSeventeen.exclude_zero hm a ?_ r h₂ h₁ h₄
  refine ⟨-(z^3),neg_ne_zero.mpr (pow_ne_zero 3 g.root_ne),?_⟩
  rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),
    eval_add,eval_X,eval_C,neg_add_cancel]
  obtain ⟨S,hS⟩ := h.clock
  have he := hS.no_resonance 0
  have hf := g.col_zero
  rw [GD.unit_order g.col_ne] at he ⊢
  omega

theorem track31 (g : Routed P Q H z 2 3 99 33 75 27 3 1 6 2 17 ⟨99,33,[(⟨99,33,4,1,33⟩,[3, 3])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,L,t,hu,hl⟩ := legs.head.orbits
  have hr : 33 = 27+1*l := t.rise
  obtain rfl : l = 6 := by omega
  change PositiveSide P Q T 2 3 132 99 33 75 27 4 1 6 33 3 at t
  obtain ⟨U,V,J,A,W,h,ht⟩ := CommonRow.branch_join (a := 1) (q := 0) (i := 154)
    g.toBranch t (by
      exact ⟨z^3,by rw [g.toBranch.col_order]; decide⟩)
    rfl rfl rfl (by decide) rfl rfl (by decide) rfl (by decide)
    (by intro j h₁ h₂ h₃; omega)
  have ho := order_le_three hu (by rw [hl]; simp)
  have hm := TwoFiftyTwo.seventeen_mark g.toBranch (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) h
  obtain ⟨M,r,h₂,h₁,h₄⟩ := InnerSeventeen.flat ht ho (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide) h hm
  obtain ⟨_,_,_,a⟩ := hm.site
  obtain ⟨T',b⟩ := LongSeventeen.tail hm
  obtain ⟨hv,hw⟩ := LongSeventeen.flat_coeff hm b a r h₂ h₁ h₄
  obtain ⟨D,Y,G,_,_,hd,hy,hg,hs,hT,he,_⟩ := LongSeventeen.split_clock hm b
  rw [hT] at hv hw
  exact TallSeventeen.Reduced.impossible (TallSeventeen.normalize hd hy he hv hw) hg (by omega)

theorem track36 (g : Routed P Q H z 2 3 99 33 84 30 3 1 6 2 17 ⟨99,33,[(⟨99,33,5,1,33⟩,[3])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨T,l,L,t,hu,hl⟩ := legs.head.orbits
  have hr : 33 = 30+1*l := t.rise
  obtain rfl : l = 3 := by omega
  change PositiveSide P Q T 2 3 132 99 33 84 30 5 1 3 66 4 at t
  obtain ⟨U,V,J,A,W,h,ht⟩ := CommonRow.branch_join (a := 2) (q := 0) (i := 308)
    g.toBranch t (by
      exact ⟨z^3,by rw [g.toBranch.col_order]; decide⟩)
    rfl rfl rfl (by decide) rfl rfl (by decide) rfl (by decide)
    (by intro j h₁ h₂ h₃; omega)
  have ho := order_le_three hu (by rw [hl]; simp)
  have hm := TwoFiftyTwo.seventeen_mark g.toBranch (by decide)
    (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel) h
  obtain ⟨M,r,h₂,h₁,h₄⟩ := InnerSeventeen.flat ht ho (by decide) (by decide)
    rfl rfl (by decide) (by decide) (by decide) (by decide) h hm
  obtain ⟨_,_,_,a⟩ := hm.site
  obtain ⟨T',b⟩ := LongSeventeen.tail hm
  obtain ⟨hv,hw⟩ := LongSeventeen.flat_coeff hm b a r h₂ h₁ h₄
  obtain ⟨D,Y,G,_,_,hd,hy,hg,hs,hT,he,_⟩ := LongSeventeen.split_clock hm b
  rw [hT] at hv hw
  exact Seventeen360.impossible (TallSeventeen.normalize hd hy he hv hw) hg (by omega)

end J2.ThreeNinetyEight
