module

public import J2.TwoFiftySix.Quarter
public import J2.GD.Simple25
public import J2.Poles.SwapSelect
public import J2.Path.SingleOrbit
public import J2.Path.Covered
public import J2.ThreeTwentyThree.Table
public import J2.Residue.Descend

/-! # Exchanging the outputs in the fourth trace at the twelvefold root -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyThree
open Polynomial Residue Poles

open scoped Classical
open Opposite Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K}
    {L f : K[X]} {z J v : K}

namespace Twelve

theorem simple (h : Face 2 5 4 7 12 P Q f J) (hz : f.rootMultiplicity z = 1)
    (hv : Value (center z Q) (center z (P^3)) 5 128 7 v) :
    v^3*(eval z (derivative f))^4 = J/15 := by
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have he : eval z (derivative f) = F.eval z := by rw [hF,pow_one]; simp [derivative_mul]
  obtain ⟨_,_,path,g,t⟩ := (h.chart hz (by decide)).forced (a := 7) (b := 2)
    (by decide +kernel) (by decide) rfl
  have ht := t.endForm g path h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  rw [map_pow] at hv
  obtain ⟨T,hT,hr,hdiv⟩ := (hv.power_path (by decide) path).leading
    (by decide) t.ap t.bp t.second (t.first.inward_power 3) rfl (by decide) ht.db
  rw [t.first.initial_power] at hdiv
  norm_num at ht
  rw [he]
  linear_combination (GD.simple25 ht h.jn hT hr hdiv)/15

theorem fourfold (h : Face 2 5 4 7 12 P Q f J) (ho : Orbits f L 4 0)
    (hl : masses L = [1,1,1]) (hp : Cover.Character 3 4 0 P)
    (hq : Cover.Character 3 4 0 Q) (hv : AtIndex Q (P^3) 60 128 7 0) : False := by
  obtain ⟨w,hs,hw⟩ := hv.root_sum (r := 5) (m := 12) (c := 1) (by rw [map_one,one_mul,h.second])
    one_ne_zero h.monic h.degree (by decide) (by decide) (by decide)
  have ht (z : K) (hz : z ∈ f.roots.toFinset) :
      Value (center z Q) (center z (P^3)) 5 128 7 (w z) := by
    have hh := hw z ((mem_roots h.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz))
    rw [(GD.OrbitCubic.unit_order ho hl hz).2] at hh
    exact hh
  obtain ⟨S,hS⟩ := h.clock
  apply GD.OrbitCubic.impossible hS ho h.monic hl (div_ne_zero h.jn
    (by norm_num : (15:K) ≠ 0)) hs
  · intro z hz y hy he
    exact Cover.agree hq (hp.pow 3) (by decide) (a := 3) (by decide) (by decide) (by decide)
      (by decide) (GD.OrbitCubic.unit_order ho hl hz).1 he (ht z hz) (ht y hy)
  exact fun z hz => simple h (GD.OrbitCubic.unit_order ho hl hz).2 (ht z hz)

theorem split (h : Chart P Q 2 5 16 3 12) (hv : Value Q (P^3) 60 512 18 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,g,t,u,he|⟨ht,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split g (transfer h.parent_index path.border_eq.1)
    (grid_one _) (grid_one _) t u ht s hm
  rw [show live 2 5 16 3 12 0 1 12 = [⟨5,4,4,7,0,[1,1,1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩ := hl
  rw [h₀] at ho
  obtain ⟨p,q,J,hp,hq,hc⟩ := normalized_child g t u s
  have hx := (hv.power_path (by decide) path).next_power (by decide) t.ap t.bp t.first t.second
    (j := 7) (M := 128) rfl (by decide)
  have hy := hx.scale_zero hq (p^3)
  rw [map_pow,← mul_pow] at hy
  exact fourfold hc ho h₁
    (TwoFiftySix.scale_character (t.first.focus_character_of_dvd t.bp (by decide) (by decide)) p)
    (TwoFiftySix.scale_character (t.second.focus_character_of_dvd t.bp (by decide) (by decide)) q) hy

end Twelve

theorem fourthTrace (g : Routed P Q H z 2 5 48 16 48 16 4 1 16 3 12 ⟨48,16,[]⟩) : False := by
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 5) rfl rfl
  obtain ⟨hz,_⟩ := g.toBranch.single_orbit (l := 5) (by decide) (by decide +kernel)
  apply Twelve.split (h.chart hz (by decide))
  refine h.swap_select hz (l := 4) ?_ (by decide) (by decide) (by decide)
    (G := 128) rfl (H := 320) rfl (by decide) (j := 67) rfl (by decide)
    (by decide) (by decide) (by decide)
  intro t ht
  have := Cover.two_orders h.monic.ne_zero ht
  rw [hz,h.degree] at this
  omega

end J2.ThreeTwentyThree
