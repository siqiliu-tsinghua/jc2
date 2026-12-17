module

public import J2.TwinTriples.Child
public import J2.Poles.NestedSplit
public import J2.Residue.Descend
public import J2.Residue.FirstIndex

/-! # Three splitting patterns for either quadruple parent -/

@[expose] public section
noncomputable section
namespace J2.TwinTriples
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K]
    {P Q R B U V H : Plane K} {f g l A Z S T : K[X]} {J z a b x y u v : K}
variable [IsAlgClosed K]
open Opposite

theorem choices : (live 5 7 16 6 4 0 1 4).all (fun q =>
    decide (q.a = 3 ∧ q.b = 1 ∧ q.d = 4 ∧ q.e = 3 ∧
      (q.zero = 3 ∨ 3 ∈ q.orders))) = true := by
  decide +kernel

theorem parent (h : Face 5 7 16 6 8 P Q f J) (hz : f.rootMultiplicity z = 4)
    (hx : Value (center z P) (center z Q) 20 500 36 x)
    (hy : Value (center z P) (center z Q^2) 20 500 147 y) : Law J x y := by
  have hc := h.chart hz (by decide)
  obtain ⟨U,V,i,j,d,e,path,c,t,u,he|⟨hlt,H,g,hm⟩⟩ := hc.resolve
  · exact absurd (c.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split c c.parent_index
    (grid_one _) (grid_one _) t u hlt g hm
  obtain ⟨rfl,rfl,rfl,rfl,hz'⟩ := of_decide_eq_true (List.all_eq_true.mp choices _ hl)
  obtain ⟨α,β,J',ha,hb,hf⟩ := c.split_coordinates t u g
  obtain ⟨w,hw⟩ : ∃ w : K, (GD.unitLeading (col H)).rootMultiplicity w = 3 := by
    rcases hz' with hz'|hz'
    · exact ⟨0,ho.order_zero.trans hz'⟩
    obtain ⟨w,_,hw⟩ := Cluster.realize (g.col_ne t.bp) ho hz'
    exact ⟨w,(GD.unit_order (g.col_ne t.bp) w).trans hw⟩
  have hJ : Face 5 7 4 3 4 (MvPolynomial.C α*focus 3 1 20 U)
      (MvPolynomial.C β*focus 3 1 28 V) (GD.unitLeading (col H)) (α*β*J) := by
    refine ⟨hf.left,hf.right,hf.coprime,hf.dp,hf.bound,hf.monic,hf.degree,hf.clock,
      hf.first,hf.second,mul_ne_zero (mul_ne_zero ha hb) h.jn,?_⟩
    have hh := inward_source t.first t.second (path.keep (h.centered z))
    norm_num at hh
    rw [localJac_scale,focus,focus,map_mul MvPolynomial.C (α*β) J,mul_assoc]
    exact congrArg (MvPolynomial.C (α*β) * ·) hh
  apply Law.restore ha hb
  apply child hJ hw
  · have ht := (hx.shifts (by decide) path).next (by decide) t.ap t.bp t.first t.second
      (j := 9) (M := 200) rfl (by decide)
    exact ht.scale ha β
  have ht : AtIndex (focus 3 1 20 U) ((focus 3 1 28 V)^2) 20 200 36 y := by
    rw [← t.second.focus_power]
    exact (square path hy (by decide)).next (by decide) t.ap t.bp t.first
      (t.second.inward_power 2) rfl (by decide)
  rw [mul_pow,← map_pow]
  exact ht.scale ha (β^2)

end J2.TwinTriples
