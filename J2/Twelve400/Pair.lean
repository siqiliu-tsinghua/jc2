module

public import J2.Twelve400.Six
public import J2.GD.Simple34
public import J2.Residue.SwitchedDelay

/-! # The contribution of a double point that splits at the half slope -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

structure Pair (P Q H : Plane K) (l : K[X]) : Prop where
  chart : Chart P Q 3 4 4 5 2
  tie : Tie P Q 3 4 2 1 2
  cut : Cut 3 4 4 5 2 1 2 6 9
  split : Split P Q H 3 4 2 1 2
  orbits : Orbits (unitLeading (col H)) l 2 0
  masses : Opposite.masses l = [1]

theorem pair (h : Chart P Q 3 4 4 5 2) : ∃ H l, Pair P Q H l := by
  obtain ⟨H,l,t,u,w,_,ho,hs⟩ := unique_split h h.parent_index
    (by decide +kernel) (a := 1) (b := 2) (d := 6) (e := 9) (j := 0) (l := [1])
    (by decide +kernel) (by decide)
  exact ⟨_,_,h,t,u,w,ho,hs⟩

theorem Pair.delay (g : Pair P Q H l) (hi : i < 7 ∨ i = 7 ∧ 0 < j)
    (hg : x K^j ∣ zoom 1 2 G) (hj : j ≤ 1)
    (hv : Value P (G*Q) 6 256 i v) : v = 0 := by
  by_contra hn
  have t := g.tie
  rw [← pow_one Q] at hv
  obtain ⟨s,W,he,hw⟩ := hv.power_child hn (by decide) t.ap t.bp t.second t.first hg
    (M := 128) (by omega)
  rw [pow_one] at hw
  apply hn
  refine g.chart.after_split t g.cut g.split hw (by omega) ?_
  intro z m hm ho
  rw [← unit_order (g.split.col_ne t.bp)] at ho
  have hz : z ≠ 0 := by intro e;rw [e,g.orbits.order_zero] at ho;omega
  rw [g.orbits.order hz] at ho
  have hh := (Opposite.masses_mem l).mpr ⟨z^2,(root_mem g.orbits.ne).mpr (by omega),ho⟩
  rw [g.masses,List.mem_singleton] at hh
  rw [hh]
  exact .inr ⟨by decide,11,2,by decide +kernel,by decide,rfl,by omega,by decide⟩

theorem Pair.nonzero (g : Pair P Q H l) (hv : Value P Q 6 256 7 0) : False := by
  have t := g.tie
  obtain ⟨a,b,J,ha,_,h⟩ := normalized_child g.chart t g.cut g.split
  have hp := (t.first.focus_character (u := 1) t.bp (by decide) (by decide)).scale a
  have hq := (t.second.focus_character (u := 1) t.bp (by decide) (by decide)).scale b
  have hw := hv.next (j := 11) (M := 128) (by decide) t.ap t.bp t.first t.second rfl (by decide)
  obtain ⟨z,_,hz,hu⟩ := (hw.scale_zero ha b).recover_one h.first h.monic h.degree (by decide)
    (by decide) (by decide) hp hq (a := 1) (by decide) (by decide) g.orbits g.masses
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  obtain ⟨A,B,R,he,hd,hr,ht⟩ := (h.chart hz (by decide)).contribution
    h.first h.second (h.centered z) (a := 11) (b := 2) (d := 1)
    (by decide +kernel) (by decide) rfl rfl (by decide) rfl (by decide) hF hu
  norm_num at he
  have hh := GD.simple34 he h.jn hd hr ht
  simp [h.jn] at hh

end J2.Twelve400
