module

public import J2.MomentOrder.Hankel
public import J2.MomentOrder.Chart
public import J2.Poles.Face
public import J2.Residue.WeightedChild

/-! # Two weighted residues at the first order visible at the opposite triple -/

@[expose] public section
noncomputable section
namespace J2.QuarticSeven
open Polynomial Residue Poles Cluster

open MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W G : Plane K} {z w v J : K} {i j p q : ℕ}

structure Seven (P Q R : Plane K) (w J : K) : Prop
    extends Poles.Data 3 5 20 6 10 8 P Q R (X^7*(X-C w)^3) J where
  opp : w ≠ 0
  angle : Tie P Q 3 5 7 14 5

namespace Seven
variable (h : Seven P Q R w J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem first_row : border P = C (1:K)*((X-C 0)^21*(X-C w)^9) := by
  rw [h.first,map_one,one_mul,map_zero,sub_zero,mul_pow,← pow_mul,← pow_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem second_row : border Q = C (1:K)*((X-C 0)^35*(X-C w)^15) := by
  rw [h.second,map_one,one_mul,map_zero,sub_zero,mul_pow,← pow_mul,← pow_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem early (hi : 5*i < 210+14*q) (hv : Value P (y K^q*Q) 21 384 i v) (hl : q ≤ 2) :
    v = 0 := by
  have ht : Bound (inward 14 5) (y K^q*Q) (-↑(14*q+490:ℕ)) :=
    (((bound_y _ _).pow _).mul h.angle.second).mono (by rw [inward_one]; push_cast; omega)
  have hd : x K^(14*q+490) ∣ zoom 14 5 (y K^q*Q) := ⟨_,zoom_eq ht⟩
  by_contra hn
  have := hv.zoom_min hn (by decide) h.angle.ap h.angle.bp h.angle.first hd (by omega)
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem switched_early (hi : 5*i < 112+14*q) (hv : Value Q (y K^q*P^2) 35 384 i v)
    (hl : q ≤ 2) : v = 0 := by
  have ht : Bound (inward 14 5) (y K^q*P^2) (-↑(14*q+588:ℕ)) :=
    (((bound_y _ _).pow _).mul (h.angle.first.pow 2)).mono (by rw [inward_one]; push_cast; omega)
  have hd : x K^(14*q+588) ∣ zoom 14 5 (y K^q*P^2) := ⟨_,zoom_eq ht⟩
  by_contra hn
  have := hv.zoom_min hn (by decide) h.angle.ap h.angle.bp h.angle.second hd (by omega)
  omega

theorem lower (hi : 5*i < 210+14*q) (hq : q < 2)
    (hv : AtIndex P (y K^q*Q) 30 384 i v) : v = 0 := by
  have ht := hv.only (k := 21) (l := 9) (by decide) (by decide) (by omega)
    one_ne_zero h.opp.symm h.first_row (h.source.multiple _) (by decide) (by omega)
  exact h.early hi (by simpa [center] using ht) (by omega)

theorem switched_lower (hi : i ≤ 22+2*q) (hq : q < 2)
    (hv : AtIndex Q (y K^q*P^2) 50 384 i v) : v = 0 := by
  have ht := hv.only (k := 35) (l := 15) (by decide) (by decide) (by omega)
    one_ne_zero h.opp.symm h.second_row (show PowerSource Q (y K^q*P^2) 100 120 6 from
      ⟨P,60,2,dvd_mul_left _ _,rfl,h.source.swap⟩) (by decide) (by omega)
  apply h.switched_early (q := q) (i := i) (by omega) _ (by omega)
  simpa [center] using ht

theorem switched : AtIndex Q (y K^2*P^2) 50 384 27 0 := by
  rw [← vertical_X,← map_pow]
  refine power_top h.source.swap (by decide) h.table.second h.table.first
    (by rw [h.second,natDegree_pow,h.degree]) (by decide) (by decide)
    (E' := 300) rfl (F' := 180) rfl (by decide) (natDegree_X_pow 2) (monic_X_pow _)
    (by decide) ?_
  intro p hp j hj
  refine ⟨X^p,monic_X_pow _,natDegree_X_pow _,?_⟩
  rw [map_pow,vertical_X]
  exact fun _ => h.switched_lower (by omega) hp

theorem ordinary : AtIndex P (y K^2*Q) 30 384 47 0 := by
  have t : Table P Q R 30 50 8 := h.table
  obtain ⟨S,g⟩ := moment_table t (by decide) (by decide) 1
  rw [pow_one] at g
  obtain ⟨T,u⟩ := moment_table t (by decide) (by decide) 2
  have h₀ (i : ℕ) (hi : i < 42) : entry R i (30-1) = 0 := by
    apply h.lower (q := 0) (i := i) (by omega) (by decide)
    rw [pow_zero,one_mul]
    exact ⟨_,_,t.forward _,rfl⟩
  have h₁ (i : ℕ) (hi : i < 45) : entry S i (30-1) = 0 := by
    apply h.lower (q := 1) (i := i) (by omega) (by decide)
    rw [pow_one]
    exact ⟨_,_,g.forward _,rfl⟩
  refine ⟨_,_,u.forward _,?_⟩
  have hₛ := h.source
  by_cases ha : entry R 42 (30-1) = 0
  · have cap := fun p (a : Plane K) (b : Table P (y K^p*Q) a 30 (p+50) 8)
        (f : Prefix P Q 30 50 8 p) (i : ℕ) (h : entry a i (30-1) ≠ 0) =>
      ceiling t (by decide) (show Source P Q 60 100 6 from hₛ)
        (by decide) (E' := 180) rfl (F' := 300) rfl (by decide) f b h
    have p₀ : Prefix P Q 30 50 8 0 := by intro p hp; omega
    have t₀ : Table P (y K^0*Q) R 30 (0+50) 8 := by simpa using t
    have p₁ := p₀.succ t₀ fun i => by
      by_contra hn
      have := cap _ _ t₀ p₀ i hn
      rcases (show i < 42 ∨ i = 42 by omega) with hi|rfl
      · exact hn (h₀ _ hi)
      exact hn ha
    have t₁ : Table P (y K^1*Q) S 30 (1+50) 8 := by simpa using g
    have p₂ := p₁.succ t₁ fun i => by
      by_contra hn
      have := cap _ _ t₁ p₁ i hn
      exact hn (h₁ _ (by omega))
    by_contra hn
    have := cap _ _ u p₂ 47 hn
    omega
  have hr := t.source h.source (by decide) (E' := 180) rfl (F' := 300) rfl
  have hv := back_hankel t (by decide) (by decide) g u hr (by decide)
    (d := 6) (by decide) rfl (i := 126) (by decide) (back_bound t rfl h₀)
    ((back_coeff t (i := 42) rfl).trans_ne ha) (k := 131) (back_bound g rfl h₁)
    (j := 137) (by decide) (by decide)
  exact (back_coeff u (j := 137) rfl).symm.trans hv

theorem opposite :
    Value (center w P) (center w (y K^2*Q)) 9 384 47 0 ∧
    Value (center w Q) (center w (y K^2*P^2)) 15 384 27 0 := by
  obtain ⟨u,v,hu,hv,he⟩ := h.ordinary.split (k := 21) (l := 9) (by decide) (by decide)
    (by decide) one_ne_zero h.opp.symm h.first_row
  obtain ⟨r,s,hr,hs,he'⟩ := h.switched.split (k := 35) (l := 15) (by decide) (by decide)
    (by decide) one_ne_zero h.opp.symm h.second_row
  simp only [center,map_zero,add_zero,subst_id] at hu hr
  rw [h.early (by decide) hu (by decide),zero_add] at he
  rw [h.switched_early (by decide) hr (by decide),zero_add] at he'
  exact ⟨he.symm ▸ hv,he'.symm ▸ hs⟩

end Seven

end J2.QuarticSeven
