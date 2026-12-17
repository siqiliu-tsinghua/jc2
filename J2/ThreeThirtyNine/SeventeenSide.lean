module

public import J2.Residue.SideSeries
public import J2.Seven.Entry
public import J2.Path.SingleOrbit
public import J2.Path.Apply

/-! # The seventh order cluster below the side of slope seventeen halves -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyNine
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T : Plane K} {z : K}

theorem seventeen_side (g : Routed P Q H z 2 3 96 16 28 8 4 1 4 3 7
    ⟨96,16,[(⟨96,16,17,2,16⟩,[4])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 16 = 8+2*l := s.rise
  have hl : l = 4 := by omega
  subst l
  change PositiveSide P Q L 2 3 112 96 16 28 8 17 2 4 80 15 at s
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hw,hb,hz⟩ := side_series g.toBranch s h
    (h.only_center g.centered (by decide)) (a := 6) (by decide) (.inl (by decide))
    (d := 9) (by decide) rfl rfl (e := 97) rfl (i := 89) (by decide) (j := 4)
    rfl (N := 32) (by decide) (by decide) (by decide) (by intro y hy; constructor <;> omega)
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

end J2.ThreeThirtyNine
