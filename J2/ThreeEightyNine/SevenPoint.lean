module

public import J2.ThreeEightyNine.SevenUnit
public import J2.MomentOrder.Shallow
public import J2.Residue.CarryPowers
public import J2.Residue.RationalWeight
import J2.Residue.RootSum
public import J2.Poles.Translate
public import J2.Cover.Full
public import J2.Path.SingleOrbit

/-! # The unique heavy residue in the first five moments -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Seven
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ} {M : ℕ → K[X]} {A : ℕ → Plane K}

open scoped Classical
open Cluster

structure Point (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends
    Data 3 7 5 4 10 6 P Q R f J where
  seven : f.rootMultiplicity 0 = 7
  small : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1

theorem input (g : Routed P Q H z 3 7 45 10 45 10 5 1 5 4 7 ⟨45,5,[]⟩) :
    ∃ P Q R : Plane K, ∃ f J, Point P Q R f J := by
  obtain ⟨hz,hl⟩ := g.toBranch.single_orbit (l := 1) (by decide) (by decide +kernel)
  obtain ⟨U,V,W,a,h,_,_⟩ := Cover.full g.toBranch (γ := 6) rfl rfl
  have ho (t : K) : ((GD.unitLeading (col H)).comp (X+C (z^5))).rootMultiplicity t =
      (GD.unitLeading (col H)).rootMultiplicity (t+z^5) := by
    rw [order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  refine ⟨_,_,_,_,_,h.translate (z^5),by rw [ho,zero_add,hz],?_⟩
  intro t ht
  rw [ho]
  exact hl _ (by simpa using ht)

namespace Point
variable (h : Point P Q R f J)
include h

theorem light (hi : i ≤ 8)
    (hv : Value (center z (P^2)) (center z (G*Q)) (6*1) 100 i v) : v = 0 := by
  have hp : PowerSource P (G*Q) 15 35 4 :=
    ⟨Q,35,1,by rw [pow_one]; exact dvd_mul_left _ _,rfl,h.source⟩
  obtain ⟨_,_,hh,hq,hr⟩ := hv
  by_contra hn
  have := hh.rational_weight (by decide) hq (by omega : i+2*30 < 100)
    (hr.trans_ne hn) ((hp.denominator (by decide : 0 < 2)).centered z) (by decide)
  omega

theorem read (hi : i ≤ 8) (hw : AtIndex (P^2) (G*Q) 60 100 i v) :
    Value (center 0 (P^2)) (center 0 (G*Q)) 42 100 i v := by
  obtain ⟨d,he,hr⟩ := AtIndex.root_sum (r := 6) (m := 10) hw (c := 1)
    (by rw [map_one,one_mul,map_pow,h.first,← pow_mul]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by omega)
  have hp : 0 < f.rootMultiplicity 0 := by rw [h.seven]; decide
  have hv := hr 0 ((rootMultiplicity_pos h.monic.ne_zero).mp hp)
  rw [h.seven] at hv
  rw [← he,Finset.sum_eq_single_of_mem 0 ((GD.root_mem h.monic.ne_zero).mpr hp)]
  · exact hv
  intro z hz hn
  have ht := (GD.root_mem h.monic.ne_zero).mp hz
  have hv := hr z ((rootMultiplicity_pos h.monic.ne_zero).mp ht)
  rw [show f.rootMultiplicity z = 1 by have := h.small z hn; omega] at hv
  exact h.light hi hv

theorem early (hj : j ≤ 4) (hi : 3*i < 16+2*j)
    (hw : AtIndex (P^2) (y K^j*Q) 60 100 i v) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := (h.chart h.seven (by decide)).forced
    (a := 2) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨α,T,hu⟩ := path.carry_powers
  have hm : Carry (center 0 (P^2)) (center 0 Q) (U^2) V α T := by
    rw [map_pow,← pow_one (center 0 Q),← pow_one V]
    exact hu 2 1
  obtain ⟨W,hW,_⟩ := MomentOrder.vertical_factor t.ap (by decide : 2 < 3)
    α (zoom 2 3 T) (f := X^j) (g := 1) (z := (0:K)) (d := j) (by simp)
  rw [map_pow,vertical_X] at hW
  exact hm.early (h.read (by omega) hw) (by decide) t.ap t.bp (t.first.inward_power 2)
    t.second (d := 2*j) ⟨W,hW⟩ (by omega) (by omega)

theorem late (hw : AtIndex (P^2) (y K^4*Q) 60 100 8 0) : False := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart h.seven (by decide)).forced
    (a := 2) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨G,hG,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h.seven] at hG
  have hh := t.endForm h' path h.first h.second (h.centered 0) hG (d := 1) rfl (by decide)
    (by decide)
  obtain ⟨f',g',ht⟩ := hh.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide) (q := 23) rfl
  obtain ⟨α,T,hu⟩ := path.carry_powers
  have hm : Carry (center 0 (P^2)) (center 0 Q) (U^2) V α T := by
    rw [map_pow,← pow_one (center 0 Q),← pow_one V]
    exact hu 2 1
  obtain ⟨W,hW,hb⟩ := MomentOrder.vertical_factor t.ap (by decide : 2 < 3)
    α (zoom 2 3 T) (f := X^4) (g := 1) (z := (0:K)) (d := 4) (by simp)
  rw [map_pow,vertical_X] at hW
  obtain ⟨S,hS,hs,hd⟩ := hm.leading (h.read (by decide) hw) (by decide) t.ap t.bp
    (t.first.inward_power 2) t.second hW rfl (by decide)
    (by rw [t.first.initial_power,natDegree_pow,hh.da])
  rw [zero_mul] at hs
  rw [hb,eval_one,map_one,one_mul,t.first.initial_power] at hd
  exact no_gap ht hS hs hd

end Point

end J2.ThreeEightyNine.Seven
