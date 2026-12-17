module

public import J2.TwoSixteen.Sixth
public import J2.Poles.NestedSplit
public import J2.Sixfold.Shift

/-! # The order 18 residue on the nested fivefold chart -/

@[expose] public section
noncomputable section
namespace J2.TwinTwelve
open Polynomial Residue Cover Poles Cluster GD Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H : Plane K} {f : K[X]} {a b z J : K}

theorem eight (h : Chart P Q 2 3 16 4 8)
    (hn : Parent P 2 16 2) (hv : Value P Q 16 100 18 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,h,t,u,he|⟨hlt,H,g,hm⟩⟩ := h.resolve
  · exact absurd (h.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  have hn := transfer hn path.border_eq.1
  obtain ⟨L,ho,hl⟩ := Cluster.split h hn (grid_one _) (grid_one _) t u hlt g hm
  rw [show live 2 3 16 4 2 0 1 8 = [⟨4,3,16,8,5,[1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hl
  have hv := hv.shifts (by decide) path
  have hc : Chart (focus 4 3 16 U) (focus 4 3 24 V) 2 3 16 8 5 := by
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
  exact TwoSixteen.five hc hv' (by decide)

theorem large (h : Chart P Q 2 3 28 5 12) (t : Tie P Q 2 3 12 1 1)
    (u : Cut 2 3 28 5 12 1 1 16 4) (g : Split P Q H 2 3 12 1 1)
    (hz : (col H).rootMultiplicity z = 8) (hw : ∃ w, (col H).rootMultiplicity w = 2)
    (hv : Value P Q 24 160 31 0) : False := by
  obtain ⟨B,W,hh,he⟩ := hv.next (by decide) t.ap t.bp t.first t.second
    (j := 18) (M := 100) (by decide) (by decide)
  obtain ⟨hm,hd,⟨α,ha,hp⟩,_⟩ := g.normalized t
  have hb := hh.border_of_degree (by decide) (hm.pow 2) (by rw [natDegree_pow,hd]) ha hp
  have hx (w : K) : (border B).rootMultiplicity w = 2*(col H).rootMultiplicity w := by
    rw [hb,order_pow hm.ne_zero,unit_order (g.col_ne t.bp)]
  have hz' : (border B).rootMultiplicity z = 16 := by rw [hx,hz]
  have hv' := hh.select hz' (by decide) (by decide)
    (by decide : 18+2*(2*16) < 100) (h.focus_source t u) (by
      intro w hw _
      have hu := two_orders (g.col_ne t.bp) hw
      rw [g.degree t.bp,hz] at hu
      rw [hx]
      constructor <;> omega)
  rw [he] at hv'
  obtain ⟨α,_,hα,_,hP,_⟩ := g.powers
  have hn := Cluster.index (D := 16) (l := [2]) (g.col_ne t.bp) h.rp hα z
    (centerFace_border t.first hP z) (by simpa)
  exact eight (h.child t u g z hz (by decide)) hn hv'

end J2.TwinTwelve
