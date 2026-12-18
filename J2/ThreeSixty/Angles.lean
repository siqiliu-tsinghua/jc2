module

public import J2.Path.Covered
public import J2.Path.Apply
public import J2.Residue.SingleSeries
public import J2.OddAngle.Eleven

/-! # The first residue excludes both odd-angle columns at horizontal order eighty -/

@[expose] public section
noncomputable section
namespace J2.ThreeSixty
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem thirteenTwenty (g : Routed P Q H z 2 3 100 20 80 20 5 1 20 4 13 ⟨80,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hU,hV,hw,_,he⟩ := single_series_character g.toBranch h
    (h.only_center g.centered (by decide)) (by decide) (N := 256) (by decide)
    (e := 25) rfl (w := 5) (by decide) (.inl (by decide))
  obtain ⟨x,hx,hv⟩ := g.toBranch.covered_zero hf hU hV (a := 1) (l := 5) (i := 21) (N := 256)
    ⟨B,W,hw,he 21 (by decide) (by decide)⟩ (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (OddAngle.thirteen hf hx hv).1 rfl

theorem fourteenTwenty (g : Routed P Q H z 2 3 100 20 80 20 5 1 20 4 14 ⟨80,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hU,hV,hw,_,he⟩ := single_series_character g.toBranch h
    (h.only_center g.centered (by decide)) (by decide) (N := 256) (by decide)
    (e := 25) rfl (w := 5) (by decide) (.inl (by decide))
  obtain ⟨x,hx,hv⟩ := g.toBranch.covered_zero hf hU hV (a := 1) (l := 5) (i := 21) (N := 256)
    ⟨B,W,hw,he 21 (by decide) (by decide)⟩ (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (OddAngle.fourteen hf hx hv).1 rfl

end J2.ThreeSixty
