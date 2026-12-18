module

public import J2.Twenty345.Variation.Proof
public import J2.Twenty345.Reverse.Fifth
public import J2.Minors.Stationary

/-! # The first variation excludes the split of width nine halves -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J u v a b c z : K} {f A B F G L H : K[X]}
    {T : ℕ → Plane K} {s : Finset K} {m : K → ℕ}
open Poles Minors
open ClockReduction TwoFiftyFive.Triple

theorem impossible (g : Link f s m u c A L v) (h : mute s id m A) : False := by
  obtain ⟨V,hV⟩ := Good.over_prime K (by decide : Nat.Prime 7)
  obtain ⟨_,_,hp⟩ := state g h V
  exact hp.conditions.impossible

variable (h : Input P Q R f J)
include h

theorem uniform :
    ∃ a : K, 5*coeffX P 1 = 2*f*(5*f*derivative (C a)-3*derivative f*C a) := by
  choose T ht using MomentOrder.moment_table h.table (by decide) (by decide)
  obtain ⟨α,k,h₀⟩ := h.spots
  obtain ⟨s,m,u,A,L,v,g,_,ha⟩ := h.link_spots h₀ ht
  obtain ⟨B,hp⟩ := primitive h
  obtain ⟨a,b,he⟩ := mode h g hp
  have hb : b = 0 := by
    by_contra hn
    exact impossible g (quiet h g h₀ ht ha hp he hn)
  rw [hb,map_zero,zero_mul,add_zero] at he
  exact ⟨a,he ▸ hp⟩

theorem first_row :
    ∃ u : K, coeffX P 1+derivative (border P)*C u = 0 := by
  obtain ⟨a,ha⟩ := uniform h
  refine ⟨3*a/5,?_⟩
  have hc : 5*C (3*a/5) = 3*C a := by
    simpa only [map_mul,map_ofNat] using congrArg C (by ring : (5:K)*(3*a/5) = 3*a)
  rw [h.first]
  norm_num [derivative_pow,map_ofNat] at ha ⊢
  apply mul_left_cancel₀ (by norm_num : (5:K[X]) ≠ 0)
  linear_combination ha+2*f*derivative f*hc

theorem seventh_row (ht : Moments P Q T) :
    ∃ u : K, ∀ j : ℕ, (forward T 40 j).coeff 7 = j*u*(forward T 40 (j-1)).coeff 6 := by
  obtain ⟨a,hp⟩ := uniform h
  obtain ⟨α,k,h₀⟩ := h.spots
  refine ⟨3*a/5,?_⟩
  intro j
  apply mul_left_cancel₀ (by norm_num : (5:K) ≠ 0)
  rw [seventh h h₀ ht hp]
  have hr : Hankel.Read P (y K^(j-1)*Q) P 40 128 (forward T 40 (j-1)) :=
    ⟨_,(ht _).forward _,rfl⟩
  rw [h.base_row h₀ hr,moment,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [act,derivative_pow]
  ring

theorem fifth_zero (ht : Moments P Q T) :
    (principalDet (forward T 40) 5).coeff 31 = 0 := by
  obtain ⟨a,ha⟩ := seventh_row h ht
  exact displaced (k := 6) (fun j => X_pow_dvd_iff.mpr (h.low ht j)) ha 5

omit h in
theorem three {l : ℕ} (g : Reverse.Window P Q R f J l) : l = 3 := by
  choose T ht using MomentOrder.moment_table g.table (by decide) (by decide)
  rcases g.width with rfl|e
  · have he := g.fifth_degree ht
    norm_num at he
    have hh := fifth_zero g.toInput ht
    rw [← he,coeff_natDegree,leadingCoeff_eq_zero] at hh
    rw [hh,natDegree_zero] at he;contradiction
  exact e

theorem window : ∃ U V W, Reverse.Window U V W f J 3 := by
  obtain ⟨U,V,W,l,g⟩ := Reverse.windows h
  exact ⟨U,V,W,three g ▸ g⟩

end J2.Twenty345.Variation
