module

public import J2.Twelve400.Central
public import J2.Cover.Recover
public import J2.Cover.Representatives

/-! # The two global tests at the half-slope split -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

open MomentOrder

theorem low_delay (g : Face 3 4 28 7 12 P Q f J)
    (ho : Orbits f l 2 0) (hl : Opposite.masses l = [6]) (hi : i ≤ 58)
    (hv : AtIndex Q (G*P^2) 48 512 i v) : v = 0 := by
  obtain ⟨D,T,ht,rfl⟩ := hv
  by_contra hn
  obtain ⟨z,k,U,W,hk,_,he,hp,hw,hn⟩ := ht.pole (by decide) (by omega : i < 512) hn
  rw [g.second,order_pow g.monic.ne_zero] at he
  have hz' := (root_mem g.monic.ne_zero).mpr (show 0 < f.rootMultiplicity z by omega)
  have hz := (ho.common_order (n := 6) (by simp [hl]) hz').2
  rw [hz] at he
  subst k
  have h : Value (center z Q) (center z (G*P^2)) 24 512 i _ := ⟨_,_,hp,hw,rfl⟩
  rw [map_mul,map_pow] at h
  exact hn (switched_delay (g.chart hz (by decide)) hi h)

theorem Scene.early (g : Scene P Q R H f l J 1 28 7 [6]) (hi : i ≤ 41)
    (hv : AtIndex Q (P^2) 80 1024 i v) : v = 0 := by
  have h := g.data
  have t := g.tie
  have hu := at_heavy (r := 4) (l := 4) hv (h.source.swap.power 2) one_ne_zero (by simpa using h.second)
    h.monic h.degree (by decide) (by decide) g.atOrigin (by decide) g.light (by decide)
    (by omega) (by omega)
  by_contra hn
  have hv' : Value Q (1*P^2) 48 1024 i v := by rwa [one_mul]
  obtain ⟨j,W,he,hw⟩ := hv'.power_child hn (by decide) t.ap t.bp t.first t.second
    (l := 0) (by rw [pow_zero];exact one_dvd _) (M := 512) (by decide)
  obtain ⟨a,b,J',ha,hb,hf⟩ := normalized_child g.chart t g.cut g.split
  have hr := hw.scale hb (a^2)
  rw [map_pow,mul_left_comm,← mul_pow] at hr
  exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 ha) hb) hn
    (low_delay hf g.orbits g.masses (by omega) hr)

theorem Scene.weight (g : Scene P Q R H f l J 1 28 7 [6]) :
    Value Q (y K^1*P^2) 48 1024 43 0 := by
  have h := g.data
  have hs : PowerSource Q (y K^1*P^2) 80 120 4 :=
    ⟨_,_,2,dvd_mul_left _ _,rfl,h.source.swap⟩
  refine at_heavy (r := 4) (l := 4) ?_ hs one_ne_zero (by simpa using h.second) h.monic h.degree
    (by decide) (by decide) g.atOrigin (by decide) g.light (by decide) (by decide) (by decide)
  rw [pow_one,← vertical_X]
  apply power_top h.source.swap (by decide) h.table.second h.table.first
    (by rw [h.second,natDegree_pow,h.degree]) (by decide) (by decide)
    (E' := 400) rfl (F' := 300) rfl (by decide) natDegree_X monic_X (by decide)
  intro q hq j hj
  obtain rfl : q = 0 := by omega
  refine ⟨1,monic_one,natDegree_one,?_⟩
  intro v hv
  rw [map_one,one_mul] at hv
  exact g.early (by omega) hv

theorem Scene.low (g : Scene P Q R H f l J 1 28 7 [6]) : False := by
  have h := g.data
  have hv : Value P (Q^1) 36 1024 23 0 := single_test h.source (by decide)
    h.table.first h.table.second h.first h.monic h.degree (by decide) (by decide)
    (by decide) (E' := 300) rfl (F' := 400) rfl (by decide) g.atOrigin
    (by decide) g.light (by decide) (by decide) (by decide) (by decide)
  rw [pow_one] at hv
  have t := g.tie
  obtain ⟨a,b,J',ha,hb,hf⟩ := normalized_child g.chart t g.cut g.split
  have hd := hv.next (j := 33) (M := 512) (by decide) t.ap t.bp t.first t.second rfl (by decide)
  have hp := (t.first.focus_character (u := 1) t.bp (by decide) (by decide)).scale a
  have hq := (t.second.focus_character (u := 1) t.bp (by decide) (by decide)).scale b
  obtain ⟨z,hz,ho,hu⟩ := (hd.scale_zero ha b).recover_one hf.first hf.monic hf.degree
    (by decide) (by decide) (by decide) hp hq (a := 1) (by decide) (by decide) g.orbits g.masses
  have hw := (g.weight.weighted_child (j := 60) (M := 512) (by decide) t.ap t.bp
    t.second t.first rfl (by decide)).normalize_child hb a
  have hw' := hw.recover hf.second hf.monic hf.degree (by decide) (by decide) (by decide)
    hq ((hp.pow 2).weight t.bp 1) t.bp (a := 1) (by decide) (by decide) hz ho (by decide)
    (by
      intro u he
      have hn : u ≠ 0 := fun e => by rw [e,zero_pow (by decide)] at he;exact pow_ne_zero 2 hz he.symm
      rw [g.orbits.order hn,he,← g.orbits.order hz,ho])
    (by
      intro u he hn
      obtain ⟨x,hx,_,hc⟩ := g.orbits.one_class g.masses
      have hu := (g.orbits.common_order (n := 6) (by simp [g.masses])
        ((root_mem hf.monic.ne_zero).mpr he)).1
      exact (hn ((hc _ hu he).trans (hc _ hz (by omega)).symm)).elim)
  rw [map_mul _ (y K^1),map_pow _ _ 2] at hw'
  exact fork_impossible (hf.chart ho (by decide)) hu hz
    (by rw [pow_one,border_center,border_y,X_comp];simp) hw'

end J2.Twelve400
