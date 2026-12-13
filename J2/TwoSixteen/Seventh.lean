module

public import J2.TwoSixteen.Pair
public import J2.Path.SingleOrbit
public import J2.OneNinetyTwo.Cancel

/-! # Complementary missing coefficients at the last degree 216 crossing -/

@[expose] public section
noncomputable section
namespace J2.TwoSixteen
open Polynomial Residue Poles Cluster GD

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H R : Plane K} {z J : K} {f : Polynomial K}

theorem seventh_column (h : Data 2 3 12 5 12 7 P Q R f J) (hz : f.rootMultiplicity z = 6)
    (hl : ∀ t : K, t ≠ z → f.rootMultiplicity t ≤ 2) (h₀ : f.rootMultiplicity 0 ∣ 2) :
    False := by
  apply pair (h.chart hz (by decide)) (parent_of_order (by decide) h.monic.ne_zero h.first h₀ z)
  · have he : entry R 16 23 = 0 := h.vanish (E := 144) (F := 216) (u := 75)
      (by decide) rfl rfl (by decide) rfl (by decide)
    have hm : (border P).rootMultiplicity z = 12 := by
      rw [h.first,order_pow h.monic.ne_zero,hz]
    have hv := (h.table.forward 240).select hm (by decide) (by decide)
      (by decide : 16+2*(2*12) < 240) h.source (by
        intro t ht _
        rw [h.first,order_pow h.monic.ne_zero]
        have := hl t ht
        constructor <;> omega)
    change Value _ _ _ _ _ (entry R 16 23) at hv
    rwa [he] at hv
  have hq := OneNinetyTwo.monic_of_border h.table.second (by decide)
    (by rw [h.second]; exact h.monic.pow _) (by rw [h.second,natDegree_pow,h.degree])
  obtain ⟨S,hs⟩ := table hq (by decide) (by decide) h.table.second h.table.first
  obtain ⟨B,W,hw,he⟩ := hs.power_vanish (p := 3) (i := 39) (j := 220)
    (G := 216) (H := 144) (by decide) (by decide) h.source.swap (by decide)
    rfl rfl (by decide) rfl (by decide) 240
  have hb := hw.border_of_degree (by decide) (h.monic.pow 3) (by rw [natDegree_pow,h.degree])
    one_ne_zero (by rw [map_one,one_mul,h.second])
  have hm : (border B).rootMultiplicity z = 18 := by
    rw [hb,order_pow h.monic.ne_zero,hz]
  have hv := hw.select_power hm (by decide) (by decide) (by decide : 39+2*(3*12) < 240)
    (h.source.swap.power 3) (by
      intro t ht _
      rw [hb,order_pow h.monic.ne_zero]
      have := hl t ht
      constructor <;> omega)
  rwa [he,map_pow] at hv

theorem seventh (h : Branch P Q H z 72 2 3 60 12 6 1 12 5 6) : False := by
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 2) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 7) rfl rfl
  have hh := Cover.positive_zero h
  have ho : (unitLeading (col H)).rootMultiplicity 0 = 1 ∨
      (unitLeading (col H)).rootMultiplicity 0 = 2 := by omega
  exact seventh_column g hz hl (by rcases ho with he|he <;> simp [he])

end J2.TwoSixteen
