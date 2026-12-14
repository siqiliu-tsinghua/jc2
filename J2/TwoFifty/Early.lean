module

public import J2.TwoFifty.Profile
public import J2.TwoFifty.Pairs
public import J2.GD.Four45
public import J2.Poles.Angle

/-! # The early 1/2 split gives a nonzero residue at its central quadruple -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial Poles Residue

open Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H R : Plane K}
    {f L : Polynomial K} {J w t : K}

theorem early_four (h : Face 4 5 14 7 6 P Q f J) (ho : f.rootMultiplicity 0 = 4)
    (hl : ∀ z, z ≠ 0 → f.rootMultiplicity z ≤ 1)
    (he : AtIndex P Q 24 160 17 0) : False := by
  obtain ⟨B,T,hT,ht⟩ := he
  have hb := hT.border_of_degree (by decide) (h.monic.pow 4) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.first])
  have hu (z : K) : (border B).rootMultiplicity z = 4*f.rootMultiplicity z := by
    rw [hb,order_pow h.monic.ne_zero]
  have hv := hT.select (i := 17) (z := 0) (k := 16) (by rw [hu,ho])
    (by decide) (by decide) (by decide) h.source (by
      intro z hz _
      rw [hu]
      have := hl z hz
      norm_num
      omega)
  rw [ht] at hv
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero 0
  rw [ho] at hF
  obtain ⟨A,B,T,he,hd,hr,hdiv⟩ := (h.chart ho (by decide)).contribution
    h.first h.second (h.centered 0) (a := 17) (b := 5) (d := 2)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hF hv
  exact GD.four_residue he (by norm_num [h.jn]) hd hdiv (hr.trans (zero_mul _))

theorem no_early (h : Chart P Q 4 5 10 4 6) (t : Tie P Q 4 5 6 1 2)
    (u : Cut 4 5 10 4 6 1 2 14 7) (s : Split P Q H 4 5 6 1 2)
    (ho : Orbits (GD.unitLeading (col H)) L 2 4) (hm : Opposite.masses L = [1])
    (hv : Value P Q 24 200 12 0) : False := by
  obtain ⟨a,b,J,ha,_,hf⟩ := normalized_child h t u s
  have he := hv.next (j := 17) (M := 160) (by decide) t.ap t.bp
    t.first t.second (by decide) (by decide)
  refine early_four hf ho.order_zero ?_ (he.scale_zero ha b)
  intro z hz
  rw [ho.order hz]
  by_contra! hh
  have h' := (Opposite.masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr (by omega :
    0 < L.rootMultiplicity (z^2)),rfl⟩
  simp [hm] at h'
  omega

theorem first_order (h : Data 4 5 10 4 10 6 P Q R f J) (p : TwoHundred.Positions f w t) :
    Value (center w P) (center w Q) 24 200 12 0 := by
  have he := h.vanish (i := 12) (E := 200) (F := 250) (u := 54)
    (by decide) rfl rfl (by decide) rfl (by decide)
  have hv := (h.table.forward 200).isolate_power (i := 12) h.first h.monic h.degree
    (by decide) (by decide) (by decide) p.nd p.pos p.total h.source.single
    (by intro z hz; simp at hz; rcases hz with rfl|rfl
        · rw [p.origin]; decide
        · rw [p.light]; decide)
  rw [p.heavy,he] at hv
  exact hv

end J2.TwoFifty
