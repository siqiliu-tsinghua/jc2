module

public import J2.Path.SideSeries
public import J2.Path.Apply
public import J2.OneNinetyTwo.Satellite
public import J2.Seven.Entry

/-! # The seventh-order cluster below the side of slope eleven -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem ninth (g : Routed P Q H z 2 3 72 12 28 8 4 1 4 3 7
    ⟨72,12,[(⟨72,12,11,1,12⟩,[4])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 12 = 8+1*l := s.rise
  have hl : l = 4 := by omega
  subst l
  obtain ⟨U,V,J,h,hv⟩ := s.next_zero g.toBranch g.centered (d := 7) (t := 6)
    (i := 67) (e := 71) (j := 4) (N := 32) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl (by decide) (.inl (by decide)) (by decide) (by decide)
    (SideVanish.light (by decide)) rfl
  have hz := (GD.unit_order g.col_ne _).trans g.col_order
  obtain ⟨b,hb,hf⟩ := last_linear h.monic h.degree hz
  apply Seven.no_vanish_chart (h.chart hz (by decide))
  exact hv.only (k := 14) (l := 2) (by decide) (by decide) (by decide) one_ne_zero hb
    (by rw [h.first,hf,mul_pow,← pow_mul,map_one,one_mul]) h.source.single (by decide) (by decide)

end J2.TwoFiftyTwo
