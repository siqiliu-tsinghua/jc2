module

public import J2.OneFortyFour.LocalNine
public import J2.Residue.SideSeries

/-! # The ninefold zero behind the side of slope seven -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H L : Plane K}
    {z : K} {l : ℕ}

theorem tenth (h : Branch P Q H z 80 2 3 36 12 4 1 12 3 9)
    (s : PositiveSide P Q L 2 3 80 64 16 36 12 7 1 l 48 6)
    (w : Centered P Q 2 3 64 16 64) : False := by
  have hl : l = 4 := by have := s.rise; omega
  subst l
  obtain ⟨T,hh⟩ := w.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hw,hb,hz⟩ := side_series h s hh (hh.only_center w (by decide))
    (a := 4) (by decide) (.inl (by decide)) (d := 3) (by decide) rfl rfl
    (e := 55) rfl (i := 52) (by decide) (j := 13) rfl (N := 75) (by decide)
    (by decide) (by decide) (by intro y hy; constructor <;> omega)
  have ho := (GD.unit_order h.col_ne _).trans h.col_order
  have ht : (border B).rootMultiplicity (z^4) = 18 := by
    rw [hb,hf.first,order_pow hf.monic.ne_zero,ho]
  have hv := hw.select ht (by decide) (by decide) (i := 13) (by decide) hf.source (by
    intro t ht _
    have hh' := Cover.two_orders hf.monic.ne_zero ht
    rw [ho,hf.degree] at hh'
    rw [hb,hf.first,order_pow hf.monic.ne_zero]
    constructor <;> omega)
  rw [hz] at hv
  exact OneFortyFour.nine_value (hf.chart ho (by decide)) hv

end J2.TwoForty
