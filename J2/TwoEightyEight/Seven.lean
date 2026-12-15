module

public import J2.Residue.SideSeries
public import J2.Seven.Entry
public import J2.Path.SingleOrbit
public import J2.Path.Apply

/-! # The sevenfold residue below the side of slope nine -/

@[expose] public section
noncomputable section
namespace J2.TwoEightyEight
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R : Plane K} {z a J : K} {f W : Polynomial K}

theorem fourteenth (g : Routed P Q H z 2 3 80 16 44 12 4 1 4 3 7
    ⟨80,8,[(⟨80,16,9,1,8⟩,[4])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 16 = 12+1*l := s.rise
  have hl : l = 4 := by omega
  subst l
  change PositiveSide P Q L 2 3 96 80 16 44 12 9 1 4 64 8 at s
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hw,hb,hz⟩ := side_series g.toBranch s h
    (h.only_center g.centered (by decide)) (a := 5) (by decide) (.inl (by decide))
    (d := 5) (by decide) rfl rfl (e := 73) rfl (i := 69) (by decide) (j := 4)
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

end J2.TwoEightyEight
