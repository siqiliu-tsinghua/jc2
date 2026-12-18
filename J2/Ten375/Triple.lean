module

public import J2.Ten375.Split
public import J2.Cover.Recover
public import J2.Cubic90.Five
public import J2.Poles.Angle

/-! # Five triple points and the cubic moment at index 32 -/

@[expose] public section
noncomputable section
namespace J2.Ten375
open Polynomial Residue Poles
open scoped Classical

open Cluster MomentOrder
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V W G : Plane K} {z a b v J : K} {f L : K[X]} {i p w N : ℕ}

structure Triples (P Q H : Plane K) : Prop where
  base : Chart P Q 2 3 25 4 15
  tie : Tie P Q 2 3 15 6 5
  cut : Cut 2 3 25 4 15 6 5 35 14
  split : Split P Q H 2 3 15 6 5
  orbit : ∃ L, Orbits (GD.unitLeading (col H)) L 5 0 ∧ Opposite.masses L = [3]
  triple : ∀ t : K, 0 < (col H).rootMultiplicity t → (col H).rootMultiplicity t = 3

theorem triples (h : Chart P Q 2 3 25 4 15) :
    ∃ U V H, Shifts 2 3 4 15 P Q U V ∧ Triples U V H := by
  obtain ⟨U,V,a,b,d,e,path,g,t,c,he|⟨hlt,H,s,hm⟩⟩ := h.resolve
  · exact absurd (g.gridEnd t c he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split g (n := 25) (fun _ _ hv _ => hv)
    (grid_one _) (grid_one _) t c hlt s hm
  rw [show live 2 3 25 4 25 0 1 15 = [⟨6,5,35,14,0,[3]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hL
  obtain ⟨rfl,rfl,rfl,rfl,h₀,hl⟩ := hL
  exact ⟨_,_,_,path,g,t,c,s,⟨L,by rwa [h₀] at ho,hl⟩,
    fun _ => ho.order_of_singleton (s.col_ne t.bp) h₀ hl⟩

/-- A weight of order p costs 6p in the new index. Each triple point
costs a further 46. The truncation at four suffices through index 33. -/
theorem Triples.delay (h : Triples P Q H) (hi : 5*i < 142 + 6*min p 4)
    (hv : Value P (y K^p*Q) 30 512 i v) : v = 0 := by
  by_contra hn
  have t := h.tie
  rw [← pow_one Q] at hv
  have hh : x K^(6*min p 4) ∣ zoom 6 5 (y K^p) := by
    rw [map_pow,show zoom 6 5 (y K) = x K^6*y K from subst_y _ _,mul_pow,← pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  obtain ⟨j,W,hj,hw⟩ := hv.power_child hn (by decide) t.ap t.bp t.second t.first hh
    (M := 256) (by omega)
  rw [pow_one] at hw
  apply hn
  refine h.base.after_split t h.cut h.split hw (by omega) ?_
  intro z m hm he
  have : m = 3 := he.symm.trans (h.triple _ (by omega))
  rw [this]
  exact Or.inr ⟨by decide,23,2,by decide +kernel,by decide,rfl,by omega,by decide⟩

private theorem terminalTriple (g : Face 2 3 35 14 15 P Q f J) (hz : z ≠ 0) (ho : f.rootMultiplicity z = 3)
    (hv : Value (center z P) (center z (y K^3*Q)) 6 256 46 0) : False := by
  have h := g.chart ho (by decide)
  obtain ⟨U,V,path,h',t⟩ :=
    h.forced (by decide +kernel) (by decide : Nat.Coprime 23 2) rfl
  obtain ⟨F,hF,h₀⟩ := order_factor g.monic.ne_zero z
  rw [ho] at hF
  have form := t.endForm h' path g.first g.second (g.centered z) hF
    (d := 1) rfl (by decide) rfl
  obtain ⟨α,T,hT⟩ := path.carry
  obtain ⟨D,hD,hc,hd⟩ := hT.leading hv (by decide) t.ap t.bp t.first t.second
    (d := 0) (by rw [pow_zero,one_mul]) rfl (by decide) form.da
  rw [Minors.test_border t.ap t.bp,map_pow,border_y,eval_pow,eval_X] at hd
  obtain ⟨L,hl,hl',hd⟩ := Cubic90.unscale (pow_ne_zero 3 hz) hD (hc.trans (zero_mul _)) hd
  have hh := form.triple h₀ (by norm_num [g.jn]) hl (v := 0) (hl'.trans (zero_mul _).symm) hd
  norm_num [g.jn] at hh

theorem Triples.nonzero (h : Triples P Q H) (hv : Value P (y K^3*Q) 30 512 32 0) : False := by
  have t := h.tie
  obtain ⟨a,b,J,ha,_,g⟩ := normalized_child h.base t h.cut h.split
  obtain ⟨L,ho,hl⟩ := h.orbit
  have hp := (t.first.focus_character (u := 4) t.bp (by decide) (by decide)).scale a
  have hq := ((t.second.focus_character (u := 4) t.bp (by decide) (by decide)).scale b).weight t.bp 3
  rw [← pow_one Q] at hv
  have hw := (hv.weighted_child (j := 46) (M := 256) (by decide) t.ap t.bp
    t.first t.second (by decide) (by decide)).normalize_child ha b
  rw [pow_one] at hw
  obtain ⟨z,hz,hk,hu⟩ := hw.recover_one g.first g.monic g.degree (by decide)
    (by decide) (by decide) hp hq (a := 4) (by decide) (by decide) ho hl
  exact terminalTriple g hz hk hu

end J2.Ten375
