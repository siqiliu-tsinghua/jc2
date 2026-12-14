module

public import J2.TwoTwentyFive.Eleven
public import J2.Cover.Full
public import J2.Poles.Split

/-! # The conjugate pair of elevenfold centers on the double cover -/

@[expose] public section
noncomputable section
namespace J2.TwoForty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}


theorem fourteenth (h : Branch P Q H z 80 2 3 55 25 5 2 15 3 11) : False := by
  obtain ⟨U,V,R,J,g,hU,hV⟩ := Cover.full h (γ := 7) rfl rfl
  obtain ⟨a,ha,ho,hl⟩ := Cover.orbit h
  obtain ⟨h₀,h₀'⟩ := Cover.positive_zero h
  have ht := ho a rfl
  have hv := g.vanish (i := 16) (E := 320) (F := 480) (u := 166)
    (by decide) rfl rfl (by decide) rfl (by decide)
  have hx : Vanishes (center a U) (center a V) 22 120 16 := by
    refine Cover.orbit_zero (g.table.forward 120) g.first g.monic g.degree
      ((rootMultiplicity_pos g.monic.ne_zero).mp h₀) (by decide) hU hV (by decide)
      (a := 1) (by decide) (by decide) (by decide) (by decide) ha ht ho ?_ hv
    intro w hw hn
    have hh : (GD.unitLeading (col H)).rootMultiplicity w ≤ 5 := by
      by_cases hz : w = 0
      · subst w; omega
      have := hl w hz hn
      omega
    rintro v ⟨_,_,hr,hb,he⟩
    by_contra h'
    have := hr.weight (by omega) hb (by decide : 16+2*(2*15) < 120)
      (he.trans_ne h') (g.source.centered w) (by omega)
    omega
  exact (TwoTwentyFive.eleven_value (g.chart ht (by decide)) hx).2 rfl rfl

end J2.TwoForty
