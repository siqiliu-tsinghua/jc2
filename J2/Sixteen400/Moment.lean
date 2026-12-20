module

public import J2.Sixteen400.Split
public import J2.Sixteen400.Exclude
public import J2.Residue.ChildDelay
public import J2.MomentOrder.Single
public import J2.Residue.WeightedChild

/-! # Passing the first parent moment to the fivefold split -/

@[expose] public section
noncomputable section
namespace J2.Sixteen400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

open MomentOrder

theorem Scene.select (g : Scene P Q R H f l J) (hi : i ≤ 23)
    (hv : AtIndex P (G*Q) 60 1024 i v) : Value P (G*Q) 48 1024 i v := by
  have h := g.data
  exact at_heavy (r := 3) (l := 4) hv (h.source.multiple G) one_ne_zero
    (by simpa using h.first) h.monic h.degree (by decide) (by decide) g.main (by decide)
    g.light (by decide) (by omega) (by omega)

theorem Scene.early (g : Scene P Q R H f l J) (hi : i ≤ 21)
    (hv : AtIndex P (G*Q) 60 1024 i v) : v = 0 := by
  have ht := g.select (by omega) hv
  have t := g.tie
  by_contra hn
  rw [← pow_one Q] at ht
  obtain ⟨s,W,he,hw⟩ := ht.power_child hn (by decide) t.ap t.bp t.second t.first
    (l := 0) (by rw [pow_zero]; exact one_dvd _) (M := 256) (by omega)
  rw [pow_one] at hw
  apply hn
  refine g.chart.after_split t g.cut g.split hw (by omega) ?_
  intro z m hm ho
  rw [← unit_order (g.split.col_ne t.bp)] at ho
  have hh := simple g.orbits g.masses z (by omega)
  rw [← ho,hh]
  exact .inr ⟨by decide,7,3,by decide +kernel,by decide,rfl,by omega,by decide⟩

theorem Scene.moment (g : Scene P Q R H f l J) :
    Value P (y K^1*Q^1) 48 1024 23 0 := by
  have h := g.data
  rw [pow_one,pow_one,← vertical_X]
  apply g.select (by decide)
  apply top_test h.table (by decide) (by decide) h.source (by decide)
    (E' := 300) rfl (F' := 400) rfl (by decide) natDegree_X monic_X (by decide)
  intro p hp j hj
  obtain rfl : p = 0 := by omega
  exact ⟨1,monic_one,natDegree_one,fun _ => g.early (by omega)⟩

theorem Scene.false (g : Scene P Q R H f l J) : False := by
  have t := g.tie
  obtain ⟨a,b,J',ha,_,hf⟩ := normalized_child g.chart t g.cut g.split
  have hp := (t.first.focus_character_of_dvd (u := 4) (E := 2) t.bp (by decide)
    (by decide)).scale a
  have hq := (t.second.focus_character_of_dvd (u := 4) (E := 1) t.bp (by decide)
    (by decide)).scale b
  have hw := (g.moment.weighted_child (j := 7) (M := 256) (by decide) t.ap t.bp
    t.first t.second rfl (by decide)).normalize_child ha b
  rw [pow_one,pow_one] at hw
  obtain ⟨w,hb⟩ := balance hf g.orbits g.masses hp hq hw
  obtain ⟨S,hs⟩ := hf.clock
  exact impossible hs g.orbits hf.monic g.masses hb

end J2.Sixteen400
