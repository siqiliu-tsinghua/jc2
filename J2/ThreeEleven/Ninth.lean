module

public import J2.Poles.Split
public import J2.Poles.Angle
public import J2.Cover.Orbit
public import J2.Cover.Full
public import J2.GD.Five23.Law

/-! # The three conjugate fivefold points above the 17 to 3 crossing -/

@[expose] public section
noncomputable section
namespace J2.ThreeEleven
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem ninth (h : Branch P Q H z 102 2 3 85 17 17 3 34 14 5) : False := by
  obtain ⟨U,V,R,J,g,hU,hV⟩ := Cover.full h (γ := 20) rfl rfl
  obtain ⟨a,ha,ho,hl⟩ := Cover.orbit h
  obtain ⟨h₀,h₀'⟩ := Cover.positive_zero h
  have ht := ho a rfl
  have hv := g.vanish (i := 39) (E := 612) (F := 918) (u := 321)
    (by decide) rfl rfl (by decide) rfl (by decide)
  have hx : Vanishes (center a U) (center a V) 10 200 39 := by
    refine Cover.orbit_zero (g.table.forward 200) g.first g.monic g.degree
      ((rootMultiplicity_pos g.monic.ne_zero).mp h₀) (by decide) hU hV (by decide)
      (a := 2) (by decide) (by decide) (by decide) (by decide) ha ht ho ?_ hv
    intro w hw hn
    have hh : (GD.unitLeading (col H)).rootMultiplicity w ≤ 2 := by
      by_cases hz : w = 0
      · subst w; omega
      have := hl w hz hn
      omega
    rintro v ⟨_,_,hr,hb,he⟩
    by_contra h'
    have := hr.weight (by omega) hb (by decide : 39+2*(2*34) < 200)
      (he.trans_ne h') (g.source.centered w) (by omega)
    omega
  obtain ⟨F,hF,_⟩ := order_factor g.monic.ne_zero a
  rw [ht] at hF
  obtain ⟨A,B,T,t,hd,hr,hdiv⟩ := (g.chart ht (by decide)).contribution
    g.first g.second (g.centered a) (a := 13) (b := 2) (d := 3)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hF hx
  have hn : J/3 ≠ 0 := div_ne_zero g.jn (by norm_num)
  have he := GD.Five23.law (J := J/3) (by convert t using 1; push_cast; ring) hn hd hr hdiv
  simp [GD.Five23.Law,hn] at he

end J2.ThreeEleven
