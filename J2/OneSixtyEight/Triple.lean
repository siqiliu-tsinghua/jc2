module

public import J2.Cover.Orbit

/-! # The three conjugate triple centers over the column (40,16) -/

@[expose] public section
noncomputable section
namespace J2.OneSixtyEight
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
  {f : Polynomial K} {J z : K}

theorem triple (h : Poles.Data 2 3 8 5 16 11 P Q R f J)
    (hz : f.rootMultiplicity z = 3) (hv : Vanishes (center z P) (center z Q) 6 48 10) :
    False := by
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  obtain ⟨A,B,T,he,hd,hr,ht⟩ := (h.chart hz (by decide)).contribution
    (a := 5) (b := 2) (d := 1) h.first h.second (h.centered z)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hg hv
  have hh := he.triple hn (by norm_num [h.jn]) hd hr ht
  norm_num [h.jn] at hh

theorem exclude40 (h : Branch P Q H z 56 2 3 40 16 8 3 8 5 3) : False := by
  obtain ⟨U,V,S,J,g,hU,hV⟩ := Cover.full h (γ := 11) rfl rfl
  obtain ⟨a,ha,h₁,h₂⟩ := Cover.orbit h
  obtain ⟨h₀,h₀'⟩ := Cover.positive_zero h
  have ht := h₁ a rfl
  have hv := g.vanish (i := 10) (E := 336) (F := 504) (u := 177)
    (by decide) rfl rfl (by decide) rfl (by decide)
  apply triple g ht
  refine Cover.orbit_zero (g.table.forward 48) g.first g.monic g.degree
    ((rootMultiplicity_pos g.monic.ne_zero).mp h₀) (by decide) hU hV (by decide)
    (a := 2) (by decide) (by decide) (by decide) (by decide) ha ht h₁ ?_ hv
  intro w hw hn
  have he : (GD.unitLeading (col H)).rootMultiplicity w = 1 := by
    by_cases hz : w = 0
    · subst w; omega
    have := h₂ w hz hn
    by_contra hh
    have h3 := g.chart (z := w) (k := 2) (by omega) (by decide)
    exact absurd (h3.survives le_rfl) (by decide +kernel)
  rw [he]
  rintro v ⟨_,_,hr,hb,hv⟩
  by_contra hh
  exact absurd (hr.weight (by decide) hb (by decide : 10+2*(2*8) < 48)
    (hv.trans_ne hh) (g.source.centered w) (by decide)) (by decide)

end J2.OneSixtyEight
