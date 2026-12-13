module

public import J2.TwoSixteen.Five
public import J2.Cluster.Unique
public import J2.Cluster.Normalized
public import J2.Path.SingleOrbit

/-! # The eightfold root with three double satellites at degree 216 -/

@[expose] public section
noncomputable section
namespace J2.TwoSixteen
open Polynomial Residue Poles Cluster GD Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H R : Plane K} {z J : K} {f : Polynomial K}

/-- The reduction index two forces a fivefold origin and a single
three-element orbit. Only the origin can contribute at the selected order. -/
theorem inner (h : Chart P Q 2 3 8 3 8) (hn : Parent P 2 8 2)
    (hv : Value P Q 16 100 9 0) : False := by
  obtain ⟨H,L,t,u,g,h₀,ho,hl⟩ := unique_split h hn (by decide)
    (show live 2 3 8 3 2 0 1 8 = [⟨1,3,16,8,5,[1]⟩] by decide +kernel) (by decide)
  have hc : Chart (focus 1 3 16 P) (focus 1 3 24 Q) 2 3 16 8 5 := by
    simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply] using!
      h.child t u g 0 h₀ (by decide)
  have hh := hv.next (by decide) t.ap t.bp t.first t.second (j := 18) (M := 100)
    (by decide) (by decide)
  obtain ⟨B,W,hw,he⟩ := hh
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := g.normalized t
  have hb := hw.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) ha hp
  have hx (w : K) : (border B).rootMultiplicity w =
      2*(unitLeading (col H)).rootMultiplicity w := by
    rw [hb,order_pow hm.ne_zero]
  have hz : (border B).rootMultiplicity 0 = 10 := by
    rw [hx,unit_order (g.col_ne t.bp),h₀]
  have hv' := hw.select_zero hz (by decide) (by decide) (by decide : 18+2*(2*16) < 100)
    (h.focus_source t u) (by
      intro w hw _
      rw [hx,ho.order hw]
      have hd : L.natDegree = 1 := by rw [← masses_total,hl]; rfl
      have ht := order_le_degree L (w^3)
      constructor <;> omega)
  rw [he] at hv'
  exact five hc hv' (by decide)

theorem sixth_column (h : Data 2 3 8 3 16 5 P Q R f J) (hz : f.rootMultiplicity z = 8)
    (hl : ∀ t : K, t ≠ z → f.rootMultiplicity t ≤ 2) (h₀ : f.rootMultiplicity 0 ∣ 2) :
    False := by
  have he : entry R 9 31 = 0 := h.vanish (E := 144) (F := 216) (u := 76)
    (by decide) rfl rfl (by decide) rfl (by decide)
  have hw := h.table.forward 100
  have hh (w : K) : (border P).rootMultiplicity w = 2*f.rootMultiplicity w := by
    rw [h.first,order_pow h.monic.ne_zero]
  have hm : (border P).rootMultiplicity z = 16 := by rw [hh,hz]
  have hv := hw.select hm (by decide) (by decide) (by decide : 9+2*(2*8) < 100)
    h.source (by intro t ht _; rw [hh]; have := hl t ht; constructor <;> omega)
  change Value _ _ _ _ _ (entry R 9 31) at hv
  rw [he] at hv
  exact inner (h.chart hz (by decide)) (parent_of_order (by decide) h.monic.ne_zero
    h.first h₀ z) hv

theorem sixth (h : Branch P Q H z 72 2 3 56 16 4 1 8 3 8) : False := by
  obtain ⟨hz,hl⟩ := h.single_orbit (l := 2) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  have hh := Cover.positive_zero h
  have ho : (unitLeading (col H)).rootMultiplicity 0 = 1 ∨
      (unitLeading (col H)).rootMultiplicity 0 = 2 := by omega
  exact sixth_column g hz hl (by rcases ho with he|he <;> simp [he])

end J2.TwoSixteen
