module

public import J2.GD.Four45
public import J2.Cover.Single
public import J2.Cover.Full
public import J2.Poles.Angle

/-! # A pair of quadruple points over the double cover -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem second (h : Branch P Q H z 50 4 5 35 15 5 2 5 3 4) : False := by
  obtain ⟨U,V,R,J,g,hU,hV⟩ := Cover.full h (γ := 7) rfl rfl
  obtain ⟨a,ha,ho,hl⟩ := Cover.orbit h
  obtain ⟨h₀,h₀'⟩ := Cover.positive_zero h
  have ht := ho a rfl
  have hv := g.vanish (i := 6) (E := 400) (F := 500) (u := 106)
    (by decide) rfl rfl (by decide) rfl (by decide)
  have hx : Vanishes (center a U) (center a V) 16 120 6 := by
    refine Cover.orbit_zero (g.table.forward 120) g.first g.monic g.degree
      ((rootMultiplicity_pos g.monic.ne_zero).mp h₀) (by decide) hU hV (by decide)
      (a := 1) (by decide) (by decide) (by decide) (by decide) ha ht ho ?_ hv
    intro w hw hn
    have hh : (GD.unitLeading (col H)).rootMultiplicity w = 1 := by
      by_cases hz : w = 0
      · subst w; omega
      have hy := hl w hz hn
      obtain ⟨L,κ,hp,he⟩ := h.positions
      have hc := h.corners hp he
      rw [show (Sieve.Edge.mk 35 15 5 2 5 3 4).corners 4 5 = [(0,[4,1,1,1])]
        by decide +kernel,List.mem_singleton,Prod.mk.injEq] at hc
      have hs := h.column_positions hp
      rw [hs.order hz] at hw hy ⊢
      have hm := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem hs.ne).mpr hw,rfl⟩
      simp [hc.2] at hm
      omega
    rw [hh]
    rintro v ⟨_,_,hr,hb,he⟩
    by_contra h'
    exact absurd (hr.weight (by decide) hb (by decide : 6+2*(4*5) < 120)
      (he.trans_ne h') (g.source.centered w) (by decide)) (by decide)
  obtain ⟨F,hF,_⟩ := order_factor g.monic.ne_zero a
  rw [ht] at hF
  obtain ⟨A,B,T,he,hd,hr,hdiv⟩ := (g.chart ht (by decide)).contribution
    g.first g.second (g.centered a) (a := 6) (b := 5) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hF hx
  exact GD.four_residue he (by norm_num [g.jn]) hd hdiv (hr.trans (zero_mul _))

end J2.TwoFifty
