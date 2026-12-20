module

public import J2.ThreeEightyNine.Jet.Reduce
public import J2.Eight351.Factors
import J2.Good.Valuation

/-! # Good reduction of the signed twenty-two-site configuration -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Jet
open Polynomial ClockReduction IsLocalRing

open Eight351.Reduction
open TwoFiftyFive.Triple (num part part_degree)
open scoped Classical

variable {K : Type*} [Field K] {s : Finset K} {m : K → ℕ} {r a b c x y z u v w : K}

structure Layout (s : Finset K) (m : K → ℕ) (r a b c : K) : Prop where
  nr : r ≠ 0
  count : s.card = 22
  each : Each s m
  ten : num s m 0 = 10
  nine : num s m 1 = 9
  triple : fibre s m 8 = {a,b,c}
  ab : a ≠ b
  bc : b ≠ c
  ca : c ≠ a
  signed : Signed s id (sign m) r (C 1)

theorem Layout.bound (g : Layout s m r a b c) (t : Finset K) (h : t ⊆ s) :
    (∑ i ∈ t, sign m i).natAbs < 1789 := by
  have hn := Finset.card_le_card h
  rw [g.count] at hn
  have hi (i : K) (hi : i ∈ t) : -3 ≤ sign m i ∧ sign m i ≤ 13 := by
    rcases g.each i (h hi) with e|e|e <;> norm_num [sign,e]
  have hl := Finset.sum_le_sum (s:=t) (f:=fun _ => (-3:ℤ)) (g:=sign m)
    (fun i h => (hi i h).1)
  have hu := Finset.sum_le_sum (s:=t) (f:=sign m) (g:=fun _ => (13:ℤ))
    (fun i h => (hi i h).2)
  rw [Finset.sum_const,nsmul_eq_mul] at hl hu
  omega

theorem Layout.cubic {R : Type*} [CommRing R] (g : Layout s m r a b c) (j : K → R) :
    part s j m 8 = (X-C (j a))*(X-C (j b))*(X-C (j c)) := by
  rw [part,g.triple,sites,Finset.prod_insert (by simp [g.ab,g.ca.symm]),
    Finset.prod_insert (by simp [g.bc]),Finset.prod_singleton,mul_assoc]

theorem Layout.impossible [CharZero K] (g : Layout s m r a b c) (hx : x ≠ 0)
    (p : Packet a b c x y z u v w (part s id m 1)) : False := by
  have : Fact (Nat.Prime 1789) := ⟨by decide +kernel⟩
  obtain ⟨O,hO⟩ := Good.over_prime K (Fact.out : Nat.Prime 1789)
  obtain ⟨j,t,d,q,hd,hj,hq,hi,hs⟩ := g.signed.good g.nr O (p:=1789)
    (by rw [g.count]; decide) (by rw [g.count]; decide) g.bound
  have ht := fibre_sub s m 8
  rw [g.triple] at ht
  have ha : a ∈ s := ht (by simp)
  have hb : b ∈ s := ht (by simp)
  have hc : c ∈ s := ht (by simp)
  let e := -(d⁻¹*t)
  have he (i : K) (h : i ∈ s) : d⁻¹*i+e = O.subtype (j i) := by
    have hh : i = t+d*O.subtype (j i) := hj i h
    conv_lhs => rw [hh]
    dsimp only [e]
    rw [mul_add,← mul_assoc,inv_mul_cancel₀ hd]
    ring
  have hL : ((part s j m 1).map O.subtype).comp (lin d⁻¹ e) =
      C ((d⁻¹)^((fibre s m 1).card))*part s id m 1 := by
    rw [part,part,sites_map,lin,add_comm]
    exact sites_affine _ _ _ _ _ fun i h =>
      (he i (fibre_sub s m 1 h)).symm.trans (add_comm ..)
  have hp := p.affine hL x⁻¹
  rw [he a ha,he b hb,he c hc,inv_mul_cancel₀ hx] at hp
  have hclock := (factored (red j) g.each).2.symm.trans
    (hs.numerator_eq hi (by rw [g.count]; decide))
  rw [g.cubic] at hclock
  have hm : (part s j m 1).map (residue O) = part s (red j) m 1 := sites_map ..
  exact reduce (W:=part s (red j) m 0) (fun h => g.ab (hi ha hb h)) (fun h => g.bc (hi hb hc h))
    (fun h => g.ca (hi hc ha h)) hq
    (by rw [hm,part_degree,g.nine]) (by rw [part_degree,g.ten])
    (by rw [hm]; exact hclock) hp

end J2.ThreeEightyNine.Jet
