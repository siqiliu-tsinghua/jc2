module

public import J2.ThreeNinetyEight.Table
public import J2.CommonRow.InnerSeries
import J2.Path.SideOrbits
import J2.ElevenLink.Local
import J2.MomentOrder.Group
import J2.ExtraSeven.End
import J2.FourSevens.Entry
import J2.Poles.GroupMoments

/-! # The two inner moments below an exterior slope of seven halves -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

theorem track16 (g : Routed P Q H z 3 4 81 18 33 12 3 1 3 2 11 ⟨81,9,[(⟨81,18,8,1,9⟩,[6])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨Z,l,L,t,hu,hl⟩ := legs.head.orbits
  have hr : 18 = 12+1*l := t.rise
  obtain rfl : l = 6 := by omega
  change PositiveSide P Q Z 3 4 99 81 18 33 12 8 1 6 63 7 at t
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨F,W,U,V,J,h,hs,ht⟩ := CommonRow.through (a := 5) (E := 71)
    g.toBranch t hT rfl rfl (by decide) rfl
  have ho : ∀ x : K, x ≠ 0 → (GD.unitLeading (col Z)).rootMultiplicity x ≤ 6 := by
    intro x hx
    obtain ⟨_,hf⟩ := ht.outer
    have hh := Cover.two_orders hf.monic.ne_zero hx
    rw [hf.degree,ht.zero] at hh
    omega
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  have hm : ElevenLink.Mark 12 (GD.unitLeading (col H)) (z^3) := ⟨by decide,hz,hl⟩
  obtain ⟨_,hv⟩ := ht.vanish (M := 40) (i := 3) (k := 68) (N := 1000)
    hT g.centered (by decide) hs Below.start ho (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by
      simp only [pow_zero,one_mul]
      rintro i hi v ⟨B,R,hw,rfl⟩
      exact ElevenLink.early h hm hw hi)
  rw [pow_zero,one_mul] at hv
  obtain ⟨_,_,hh,h₀⟩ := hv
  exact ElevenLink.third h hm hh h₀

open scoped Classical

private theorem seven_light (h : Face 2 3 4 3 20 P Q f J) (hi : i ≤ 4)
    (hx : Value (center z P) (center z (G*Q)) 2 32 i v) : v = 0 := by
  obtain ⟨_,_,hw,hb,he⟩ := hx
  by_contra hn
  have := hw.power_weight (by decide) hb (by omega : i+2*(2*4) < 32) (he.trans_ne hn)
    ((h.source.multiple G).centered z) (by decide)
  omega

private theorem seven_early (h : Face 2 3 4 3 20 P Q f J)
    (hm : ∀ x, f.rootMultiplicity x ≤ 1 ∨ f.rootMultiplicity x = 7) (hi : i < 4)
    (hx : AtIndex P (G*Q) 40 32 i v) : v = 0 := by
  obtain ⟨w,he,hw⟩ := hx.root_sum (c := 1) (r := 2) (m := 20)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by omega)
  rw [← he]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hp := (GD.root_mem h.monic.ne_zero).mp ht
  have hh := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  rcases hm t with hs|hs
  · rw [show f.rootMultiplicity t = 1 by omega] at hh
    exact seven_light h hi.le hh
  rw [hs,map_mul] at hh
  exact FourSevens.early (h.chart hs (by decide)) hh hi

private theorem seven_pair (h : Face 2 3 4 3 20 P Q f J) (hz : f.rootMultiplicity z = 7)
    (hm : ∀ x, f.rootMultiplicity x ≤ 1 ∨ f.rootMultiplicity x = 7)
    (h₀ : AtIndex P (y K^0*Q) 40 32 4 0) (h₁ : AtIndex P (y K^1*Q) 40 32 4 0) :
    False := by
  have ht : ∀ j < 2, Test P Q 40 32 4 j := by
    intro j hj
    interval_cases j
    · exact Test.plain h₀
    · exact Test.plain h₁
  obtain ⟨w,hw,hv⟩ := h.group_moments (a := 1) (b := 2) (k := 7) (i := 4) (N := 32)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    rfl rfl (by decide) ht (by
      intro t hp hn G v hx
      rw [show f.rootMultiplicity t = 1 by have := hm t; omega] at hx
      exact seven_light h le_rfl hx)
  obtain ⟨A,ha,_⟩ := hw.interpolate ⟨z,(mem_group (by decide)).mpr hz⟩ (by
    intro t ht
    have hr := (mem_group (by decide : 0 < 7)).mp ht
    exact FourSevens.seven (h.chart hr (by decide)) (G := 1) (by simp)
      (by rw [one_mul]; exact hv t ht))
  have := MomentOrder.group_bound f 7
  rw [h.degree] at this
  omega

theorem track33 (g : Routed P Q H z 2 3 108 24 76 20 4 1 4 3 7 ⟨108,12,[(⟨108,24,8,1,12⟩,[4])]⟩) : False := by
  obtain ⟨_,_,legs⟩ := g.legs
  obtain ⟨Z,l,L,t,hu,hl⟩ := legs.head.orbits
  have hr : 24 = 20+1*l := t.rise
  obtain rfl : l = 4 := by omega
  change PositiveSide P Q Z 2 3 132 108 24 76 20 8 1 4 84 7 at t
  obtain ⟨T,hT⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨F,W,U,V,J,h,hs,ht⟩ := CommonRow.through (a := 4) (E := 92)
    g.toBranch t hT rfl rfl (by decide) rfl
  have ho : ∀ x : K, x ≠ 0 → (GD.unitLeading (col Z)).rootMultiplicity x ≤ 4 := by
    intro x hx
    obtain ⟨_,hf⟩ := ht.outer
    have hh := Cover.two_orders hf.monic.ne_zero hx
    rw [hf.degree,ht.zero] at hh
    omega
  obtain ⟨hz,hm⟩ := ExtraSeven.masses g.toBranch
  obtain ⟨h₀,hv⟩ := ht.vanish (M := 32) (i := 4) (k := 88) (N := 1000)
    hT g.centered (by decide) hs Below.start ho (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (fun _ hi _ => seven_early h hm hi)
  obtain ⟨_,hw⟩ := ht.vanish (M := 32) (i := 4) (k := 92) (N := 1000)
    hT g.centered (by decide) hs (Below.succ Below.start h₀) ho (by decide) (by decide)
    (by decide) rfl (by decide) (by decide) (fun _ hi _ => seven_early h hm hi)
  exact seven_pair h hz hm hv hw

end J2.ThreeNinetyEight
