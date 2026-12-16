module

public import J2.Path.Covered
public import J2.Path.SideSeries
public import J2.Path.Apply
public import J2.TwoTwentyFive.Eleven

/-! # Horizontal decay at an elevenfold point of slope seventeen fifths -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyFive
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T : Plane K} {z : K}

theorem eleven (g : Routed P Q H z 2 3 85 25 85 25 4 1 15 3 11 ⟨85,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,J,hf,hU,hV,hw,_,he⟩ := single_series_character g.toBranch h
    (h.only_center g.centered (by decide)) (by decide) (N := 120) (by decide)
    (e := 19) rfl (w := 4) (by decide) (.inr ⟨by decide,by decide⟩)
  have ht : AtIndex U V (2*25) 120 16 0 := ⟨B,W,hw,he 16 (by decide) (by decide)⟩
  obtain ⟨x,hx,hv⟩ := g.toBranch.covered_zero hf hU hV ht (l := 5)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    (a := 1) (by decide) (by decide)
  exact (TwoTwentyFive.eleven_value (hf.chart hx (by decide)) hv).2 rfl rfl

end J2.ThreeThirtyFive
