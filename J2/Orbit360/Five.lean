module

public import J2.Orbit360.AxisClose

/-! # The quintuple contact of degrees 3 and 5 -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}

theorem track60 (g : Routed P Q H z 3 5 60 12 60 12 6 1 12 5 5 ⟨60,12,[]⟩) : False := by
  obtain ⟨α,β,_,_,h⟩ := Cover.full_coordinates g.toBranch (γ := 7) rfl rfl
  have hα : α ≠ 0 := by
    intro h₀
    have ht := h.first
    rw [h₀,map_zero,zero_mul,map_zero] at ht
    exact pow_ne_zero 3 h.monic.ne_zero ht.symm
  have hβ : β ≠ 0 := by
    intro h₀
    have ht := h.second
    rw [h₀,map_zero,zero_mul,map_zero] at ht
    exact pow_ne_zero 5 h.monic.ne_zero ht.symm
  rw [← reindex_C_mul,← reindex_C_mul] at h
  obtain ⟨h₀,hk,b,hb,hl⟩ := orders g.toBranch (by decide) (by decide +kernel)
  have hm := Quint.axis h (pow_ne_zero 6 g.root_ne) h₀ hk hb hl
  have hp := g.leading_left.bound.C_mul α
  have hq := g.leading_right.bound.C_mul β
  have hd := AxisFour.degree hp g.edge.pos g.edge.up (k := 2) rfl h.monic.ne_zero h₀ h.first
  have he := AxisFour.degree hq g.edge.pos g.edge.up (k := 2) rfl h.monic.ne_zero h₀ h.second
  obtain ⟨i,hi⟩ := CommonRow.index h.toFace (z := 0) (by omega) (by omega)
  have hh := hi.last (z := z^6) (by rw [hk]; decide)
  subst i
  obtain ⟨F,G,hF,hG,_⟩ := hi.witness
  refine Quint.obstruction (Quint.near_border hF) hd he ?_ (hm.read hp hq he)
    (AxisFour.regular g.minimal.keller hα hβ)
  obtain ⟨ht,hu⟩ := hF.global hp hq 1
  rw [← hu] at hG
  exact AxisFour.upper ht g.edge.pos (fun _ _ hn => hG.min hn) (by decide)

end J2.Orbit360
