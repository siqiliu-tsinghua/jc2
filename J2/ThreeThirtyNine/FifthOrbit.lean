module

public import J2.Poles.NestedSplit
public import J2.PowerTrace.Split
public import J2.GD.Five23.Law
public import J2.Cover.Orbit
public import J2.Residue.Select
public import J2.Path.Apply

/-! # The nonzero fifth-order contribution inside each of three octuple clusters -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyNine
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T : Plane K} {f : K[X]} {z J : K}
open Opposite

theorem five (h : Face 2 3 8 4 8 P Q f J) (hz : f.rootMultiplicity z = 5)
    (hl : ∀ t, t ≠ z → f.rootMultiplicity t ≤ 1) (hv : AtIndex P Q 16 128 9 0) :
    False := by
  obtain ⟨B,W,hh,he⟩ := hv
  have hb := hh.border_of_degree (by decide : 0 < 128)
    (show (border P).Monic by rw [h.first]; exact h.monic.pow _)
    (by rw [h.first,natDegree_pow,h.degree]) (one_ne_zero (α := K)) (by simp)
  have hx (t : K) : (border B).rootMultiplicity t = 2*f.rootMultiplicity t := by
    rw [hb,h.first,order_pow h.monic.ne_zero]
  have hr := hh.select (z := z) (k := 10) (by rw [hx,hz]) (by decide) (by decide)
    (i := 9) (by decide) h.source (by
      intro t ht _
      rw [hx]
      have := hl t ht
      constructor <;> omega)
  rw [he] at hr
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  obtain ⟨A,Z,R,form,hd,ht,hdv⟩ := (h.chart hz (by decide)).contribution h.first h.second
    (h.centered z) (a := 3) (b := 2) (d := 1) (by decide +kernel) (by decide) rfl rfl
    (by decide) rfl (by decide) hg hr
  have hw := GD.Five23.law (by simpa only [Nat.cast_ofNat,Nat.cast_one,div_one] using form)
    h.jn hd ht hdv
  simp [GD.Five23.Law,h.jn] at hw

theorem splits : (live 2 3 16 5 2 0 1 8).all (fun p =>
    decide (p.a = 1 ∧ p.b = 1 ∧ p.d = 8 ∧ p.e = 4 ∧
      (p.zero = 5 ∨ 5 ∈ p.orders) ∧ (p.zero ≤ 1 ∨ p.zero = 5)) &&
        p.orders.all (fun i => decide (i ≤ 1 ∨ i = 5))) = true := by
  decide +kernel

theorem octuple (h : Chart P Q 2 3 16 5 8) (hp : Parent P 2 16 2)
    (hv : Vanishes P Q 16 256 18) : False := by
  obtain ⟨U,V,a,b,d,e,path,c,t,u,he|⟨hlt,H,g,hm⟩⟩ := h.resolve
  · exact absurd (c.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split c (transfer hp path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt g hm
  have hs := List.all_eq_true.mp splits _ hl
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨rfl,rfl,rfl,rfl,hz,h₀⟩,h₁⟩ := hs
  obtain ⟨α,β,J,hα,_,hf⟩ := c.split_coordinates t u g
  obtain ⟨w,hw⟩ : ∃ w : K, (GD.unitLeading (col H)).rootMultiplicity w = 5 := by
    rcases hz with hz|hz
    · exact ⟨0,ho.order_zero.trans hz⟩
    obtain ⟨w,_,hw⟩ := Cluster.realize (g.col_ne t.bp) ho hz
    exact ⟨w,(GD.unit_order (g.col_ne t.bp) w).trans hw⟩
  have hr := (Value.shifts hv (by decide) path).next (j := 9) (M := 128) (by decide)
    t.ap t.bp t.first t.second rfl (by decide)
  refine five hf hw ?_ (hr.scale_zero hα β)
  intro v hn
  have ht := Cover.two_orders hf.monic.ne_zero hn
  rw [hf.degree,hw] at ht
  by_cases h₂ : v = 0
  · rw [h₂,ho.order_zero] at ht ⊢; omega
  rw [ho.order h₂] at ht ⊢
  by_contra! hh
  have := of_decide_eq_true (List.all_eq_true.mp h₁ _
    ((masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr (by omega : 0 < L.rootMultiplicity (v^1)),rfl⟩))
  omega

theorem fifth_orbit (g : Routed P Q H z 2 3 80 32 80 32 8 3 16 5 8 ⟨80,16,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨U,V,R,J,t,hU,hV⟩ := Cover.full h (γ := 11) rfl rfl
  obtain ⟨a,ha,ho,hl⟩ := Cover.orbit h
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero h
  have ht := ho a rfl
  have hv := t.vanish (i := 18) (E := 672) (F := 1008) (u := 345)
    (by decide) rfl rfl (by decide) rfl (by decide)
  have hn : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    obtain ⟨L,_,hx,_⟩ := h.positions
    have hm := (h.column_positions hx).total
    rw [t.degree,← (h.column_positions hx).order_zero] at hm
    omega
  apply octuple (t.chart ht (by decide))
    (parent_of_order (by decide) t.monic.ne_zero t.first (dvd_of_eq hn) a)
  refine Cover.orbit_zero (t.table.forward 256) t.first t.monic t.degree
    ((rootMultiplicity_pos t.monic.ne_zero).mp h₀) (by decide) hU hV (by decide)
    (a := 2) (by decide) (by decide) (by decide) (by decide) ha ht ho ?_ hv
  intro w hw hw'
  have hh : (GD.unitLeading (col H)).rootMultiplicity w ≤ 2 := by
    by_cases hz : w = 0
    · rw [hz,hn]
    have := hl w hz hw'
    omega
  rintro v ⟨_,_,hr,hb,he⟩
  by_contra hv'
  have := hr.weight (by omega) hb (by decide : 18+2*(2*16) < 256)
    (he.trans_ne hv') (t.source.centered w) (by omega)
  omega

end J2.ThreeThirtyNine
