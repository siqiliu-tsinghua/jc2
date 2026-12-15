module

public import J2.Path.Apply
public import J2.Path.Covered
public import J2.OneFortyFour.LocalNine
public import J2.Residue.SideSeries
public import J2.Poles.NestedSplit
public import J2.TwoForty.InnerSeven

/-! # Two ninefold centres with distinct degree ratios -/

@[expose] public section
noncomputable section
namespace J2.ThreeHundred
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem seventh (g : Routed P Q H z 2 3 80 20 36 12 4 1 12 3 9
    ⟨80,20,[(⟨80,20,11,2,20⟩,[4])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 20 = 12+2*l := s.rise
  have hl : l = 4 := by omega
  subst l
  change PositiveSide P Q L 2 3 100 80 20 36 12 11 2 4 60 9 at s
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hw,_,hz⟩ := side_series g.toBranch s h
    (h.only_center g.centered (by decide)) (a := 4) (by decide) (.inl (by decide))
    (d := 3) (by decide) rfl rfl (e := 71) rfl (i := 65) (by decide) (j := 13)
    rfl (N := 75) (by decide) (by decide) (by decide) (by intro y hy; constructor <;> omega)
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

theorem eighth (g : Routed P Q H z 3 5 48 12 36 12 4 1 12 3 9 ⟨36,4,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hU,hV,hw,_,he⟩ := single_series_character g.toBranch h
    (h.only_center g.centered (by decide)) (by decide) (N := 400) (by decide)
    (e := 28) rfl (w := 4) (by decide) (.inl (by decide))
  obtain ⟨x,hx,hv⟩ := g.toBranch.covered_zero hf hU hV (a := 1) (l := 4) (i := 25) (N := 400)
    ⟨B,W,hw,he 25 (by decide) (by decide)⟩ (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  let A := fun U V : Plane K => ∃ f J, TwoForty.InnerSeven U V f J
  have t : Nested (center x U) (center x V) 27 45 A :=
    single_nested (hf.chart hx (by decide)) (by decide +kernel)
      (d := 3) (e := 2) (j := 7) (by decide +kernel)
      (fun hf h₀ hs hp hq => ⟨_,_,hf,h₀,hs,hp,hq⟩)
  exact t.nonzero (N := 300) (j := 6)
    (by rintro P Q ⟨_,_,w⟩ he; exact w.pole he rfl) hv (by decide) rfl (by decide)

end J2.ThreeHundred
