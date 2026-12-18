module

public import J2.Residue.SideSeries
public import J2.Seven.Entry
public import J2.Path.SingleOrbit
public import J2.Path.SideOrbits
public import J2.OneFortyFour.LocalNine

/-! # Sevenfold and ninefold centres reached through integral sides -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem sideNine (g : Routed P Q H z 2 3 96 24 36 12 4 1 12 3 9 ⟨96,12,[(⟨96,24,5,1,12⟩,[4, 4, 4])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,F,s,ho,hl⟩ := hp.head.orbits
  have hh : 24 = 12+1*l := s.rise
  obtain rfl : l = 12 := by omega
  change PositiveSide P Q L 2 3 120 96 24 36 12 5 1 12 24 4 at s
  have hmass := s.bound_of_masses ho hl (a := 4) (by decide)
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hw,_,hz⟩ := side_series_bounded g.toBranch s h
    (h.only_center g.centered (by decide)) (a := 4) (by decide) (.inl (by decide))
    (d := 1) (by decide) rfl rfl (e := 29) rfl (i := 26) (by decide) (j := 13)
    rfl (N := 75) (by decide) (by decide) (by decide) hmass (by intro y hy; constructor <;> omega)
  have ho := (GD.unit_order g.col_ne _).trans g.col_order
  have hl (x : K) (hx : x ≠ z^4) : (GD.unitLeading (col H)).rootMultiplicity x ≤ 3 := by
    have := Cover.two_orders hf.monic.ne_zero hx
    rw [hf.degree,ho] at this
    omega
  have hb := hw.border_of_degree (by decide) (hf.monic.pow 2) (by rw [natDegree_pow,hf.degree])
    one_ne_zero (by rw [map_one,one_mul,hf.first])
  have hv := hw.select (z := z^4) (k := 18) (i := 13)
    (by rw [hb,order_pow hf.monic.ne_zero,ho]) (by decide) (by decide) (by decide)
    hf.source (by
      intro x hx _
      have := hl x hx
      rw [hb,order_pow hf.monic.ne_zero]
      constructor <;> omega)
  rw [hz] at hv
  exact OneFortyFour.nine_value (hf.chart ho (by decide)) hv

theorem sideSeven (g : Routed P Q H z 2 3 100 20 44 12 4 1 4 3 7 ⟨100,20,[(⟨100,20,7,1,20⟩,[4, 4])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,F,s,hf₀,hlist⟩ := hp.head.orbits
  have hh : 20 = 12+1*l := s.rise
  have hl : l = 8 := by omega
  subst l
  change PositiveSide P Q L 2 3 120 100 20 44 12 7 1 8 40 6 at s
  have hmass := s.bound_of_masses hf₀ hlist (a := 4) (by decide)
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hw,hb,hz⟩ := side_series_bounded g.toBranch s h
    (h.only_center g.centered (by decide)) (a := 5) (by decide) (.inl (by decide))
    (d := 3) (by decide) rfl rfl (e := 47) rfl (i := 43) (by decide) (j := 4)
    rfl (N := 32) (by decide) (by decide) (by decide) hmass (by intro y hy; constructor <;> omega)
  obtain ⟨ho,h₁⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  have ht : (border B).rootMultiplicity (z^4) = 14 := by
    rw [hb,hf.first,order_pow hf.monic.ne_zero,ho]
  have hv := hw.select ht (by decide) (by decide) (i := 4) (by decide) hf.source (by
    intro t ht _
    have hh' := h₁ t ht
    rw [hb,hf.first,order_pow hf.monic.ne_zero]
    constructor <;> omega)
  rw [hz] at hv
  exact Seven.no_vanish_chart (hf.chart ho (by decide)) hv

end J2.ThreeSixty
