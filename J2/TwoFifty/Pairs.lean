module

public import J2.GD.Simple25
public import J2.TwoHundred.Pairs
public import J2.Poles.NestedSplit
public import J2.Residue.ScaleZero
public import J2.Residue.CarryPowers

/-! # Three mirrored pairs at the 3/2 split of a sextuple corner -/

@[expose] public section
noncomputable section
namespace J2.TwoFifty
open Polynomial Poles Residue

open TwoHundred Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f : Polynomial K} {z J v : K}

theorem simple_value (h : Face 2 5 2 5 6 P Q f J) (hz : f.rootMultiplicity z = 1)
    (hv : Value (center z Q) (center z (P^3)) 5 160 3 v) :
    15*v^3*(eval z (derivative f))^4 = J := by
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  have he : eval z (derivative f) = F.eval z := by
    rw [hz,pow_one] at hF
    rw [hF,derivative_mul,derivative_X_sub_C]
    simp
  rw [hz] at hF
  obtain ⟨U,V,path,g,t⟩ := (h.chart hz (by decide)).forced (a := 3) (b := 2)
    (by decide +kernel) (by decide) rfl
  have ht := t.endForm g path h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  rw [map_pow] at hv
  obtain ⟨T,hT,hr,hdiv⟩ := (hv.power_path (by decide) path).leading
    (by decide) t.ap t.bp t.second (t.first.inward_power 3) rfl (by decide) ht.db
  rw [t.first.initial_power] at hdiv
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at ht
  rw [he]
  exact GD.simple25 ht h.jn hT hr hdiv

theorem no_pairs (h : Face 2 5 2 5 6 P Q f J) (hp : Pairs f) (h₁ : mirror P = P)
    (h₂ : mirror Q = Q) (he : AtIndex Q (P^3) 30 160 3 0) : False := by
  obtain ⟨d,hd,hf⟩ := hp.normalized h.monic h.degree h.clock
  refine hp.no_sum h.monic h.degree (α := 1) one_ne_zero
    (by rw [map_one,one_mul,h.second]) (by decide : 0 < 5) h₂ (by rw [map_pow,h₁]) he hd
    (t := J/(15*16*d^10*202309632)) (by simp [hd,h.jn]) ?_
  intro z v hz hv
  obtain ⟨hx,hh⟩ := hf.values hd hz
  have hs := simple_value h hz hv
  rw [hh] at hs
  refine ⟨hx,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff (by simp [hd])]
  linear_combination Cubic.q (z^2/d)*hs - 15*v^3*16*d^10*Cubic.inverse hx

theorem exclude_split (h : Chart P Q 2 5 10 4 6) (t : Tie P Q 2 5 6 3 2)
    (u : Cut 2 5 10 4 6 3 2 2 5) (s : Split P Q H 2 5 6 3 2)
    (hp : Pairs (GD.unitLeading (col H))) (hv : Value Q (P^3) 30 200 12 0) : False := by
  obtain ⟨a,b,J,_,hb,hf⟩ := normalized_child h t u s
  have he := hv.next_power (j := 3) (M := 160) (by decide) t.ap t.bp
    t.first t.second (by decide) (by decide)
  have h₁ : mirror (focus 3 2 (2*6) P) = focus 3 2 (2*6) P :=
    mirror_even t.first (by decide) (by decide) (by decide)
  have h₂ : mirror (focus 3 2 (5*6) Q) = focus 3 2 (5*6) Q :=
    mirror_even t.second (by decide) (by decide) (by decide)
  refine no_pairs hf hp ?_ ?_ ?_
  · rw [map_mul,h₁,mirror,subst_C]
  · rw [map_mul,h₂,mirror,subst_C]
  rw [mul_pow,← map_pow]
  exact he.scale_zero hb (a^3)

end J2.TwoFifty
