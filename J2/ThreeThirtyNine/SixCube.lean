module

public import J2.OneFifty.Terminal
public import J2.Cover.Grid
public import J2.Cover.Recover
public import J2.Path.Apply
public import J2.Poles.NestedSplit
public import J2.PowerTrace.Split
public import J2.Poles.Factors
public import J2.Cover.Orbit

/-! # The cubic numerator at a three-halves split with two triple children -/

@[expose] public section
noncomputable section
namespace J2.ThreeThirtyNine
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H T : Plane K} {z : K}

variable {f : K[X]} {J : K}
open Opposite

theorem twin_cube (h : Face 2 3 14 7 6 P Q f J) (hz : z ≠ 0)
    (h₁ : f.rootMultiplicity z = 3) (h₂ : f.rootMultiplicity (-z) = 3)
    (hp : Cover.Character 1 2 0 P) (hq : Cover.Character 1 2 0 Q)
    (hv : AtIndex P (Q^3) 12 160 99 0) : False := by
  have hn : z ≠ -z := fun he => hz (by linear_combination he/2)
  have hf : border P = C 1 * ((X-C z)^6*(X-C (-z))^6) := by
    rw [h.first,pair_roots h.monic h.degree h₁ h₂ hn,mul_pow,← pow_mul,← pow_mul,
      map_one,one_mul]
  obtain ⟨x,y,hx,hy,hxy⟩ := hv.split (k := 6) (l := 6) (by decide) (by decide)
    (by decide) one_ne_zero hn hf
  have he := Cover.agree hp (hq.pow 3) (by decide) (a := 1) (by decide) (by decide)
    (by decide) (by decide) hz (by simp) hx hy
  rw [show x = 0 by linear_combination (he-hxy)/2,map_pow] at hx
  obtain ⟨U,V,p,g,t⟩ := OneFifty.terminal_chart (h.chart h₁ (by decide))
  exact OneFifty.terminal g t (hx.power_shifts (by decide) p)

theorem six_cube (h : Chart P Q 2 3 16 5 6) (hp : Parent P 2 16 2)
    (hv : Vanishes P (Q^3) 12 256 114) : False := by
  obtain ⟨U,V,a,b,d,e,path,c,t,u,he|⟨hlt,H,g,hm⟩⟩ := h.resolve
  · exact absurd (c.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split c (transfer hp path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt g hm
  rw [show live 2 3 16 5 2 0 1 6 = [⟨3,2,14,7,0,[3]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,_,hl⟩ := hl
  obtain ⟨w,hw,hw'⟩ := Cluster.realize (g.col_ne t.bp) ho
    (show 3 ∈ masses L by simp [hl])
  obtain ⟨α,β,J,ha,_,hf⟩ := c.split_coordinates t u g
  have ht := (GD.unit_order (g.col_ne t.bp) w).trans hw'
  have ht' : (GD.unitLeading (col H)).rootMultiplicity (-w) = 3 := by
    rw [ho.order (neg_ne_zero.mpr hw),neg_sq,← ho.order hw,ht]
  have hh : AtIndex (focus 3 2 12 U) (focus 3 2 18 V ^ 3) 12 160 99 0 := by
    rw [← t.second.focus_power]
    exact (Value.power_shifts hv (by decide) path).next (by decide) t.ap t.bp
      t.first (t.second.inward_power 3) rfl (by decide)
  apply twin_cube hf hw ht ht'
  · exact (t.first.focus_character t.bp (by decide : 2 ∣ 3+1) (by decide)).scale _
  · exact (t.second.focus_character t.bp (by decide : 2 ∣ 3+1) (by decide)).scale _
  rw [mul_pow,← map_pow]
  exact hh.scale_zero ha _

theorem six_orbit (g : Routed P Q H z 2 3 80 32 80 32 8 3 16 5 6 ⟨80,16,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨U,V,R,J,t,hU,hV⟩ := Cover.full h (γ := 11) rfl rfl
  obtain ⟨a,ha,ho,hl⟩ := Cover.orbit h
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero h
  have ht := ho a rfl
  obtain ⟨B,W,hW,hv⟩ := t.table.power_vanish (G := 672) (H := 1008) (p := 3)
    (i := 114) (j := 2361) (by decide) (by decide) t.source (by decide) rfl rfl
    (by decide) rfl (by decide) 256
  have hb := hW.border_of_degree (by decide) (show (border U).Monic by rw [t.first]; exact t.monic.pow _)
    (by rw [t.first,natDegree_pow,t.degree]) (one_ne_zero (α := K)) (by simp)
  have hn : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    obtain ⟨L,_,hx,_⟩ := h.positions
    have hm := (h.column_positions hx).total
    rw [t.degree,← (h.column_positions hx).order_zero] at hm
    omega
  apply six_cube (t.chart ht (by decide))
    (parent_of_order (by decide) t.monic.ne_zero t.first (dvd_of_eq hn) a)
  rw [← map_pow]
  refine Cover.orbit_zero hW (hb.trans t.first) t.monic t.degree
    ((rootMultiplicity_pos t.monic.ne_zero).mp h₀) (by decide) hU (hV.pow 3) (by decide)
    (a := 2) (by decide) (by decide) (by decide) (by decide) ha ht ho ?_ hv
  intro w hw hw'
  have hh : (GD.unitLeading (col H)).rootMultiplicity w ≤ 2 := by
    by_cases hz : w = 0
    · rw [hz,hn]
    have hh := hl w hz hw'
    obtain ⟨L,κ,hc,he⟩ := h.positions
    have hm := h.corners hc he
    rw [show (Sieve.Edge.mk 80 32 8 3 16 5 6).corners 2 3 = [(0,[6,2,2])]
      by decide +kernel,List.mem_singleton,Prod.mk.injEq] at hm
    have hh' := h.column_positions hc
    rw [hh'.order hz] at hw hh ⊢
    have hm' := (masses_mem L).mpr ⟨_,(GD.root_mem hh'.ne).mpr hw,rfl⟩
    simp only [hm.2,List.mem_cons,List.not_mem_nil,or_false] at hm'
    omega
  rintro v ⟨_,_,hr,hb,he⟩
  by_contra hv'
  have := hr.power_weight (by omega) hb (by decide : 114+2*(2*16) < 256)
    (he.trans_ne hv') ((t.source.power 3).centered w) (by omega)
  omega

end J2.ThreeThirtyNine
