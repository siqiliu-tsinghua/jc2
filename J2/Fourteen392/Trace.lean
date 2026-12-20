module

public import J2.Fourteen392.Twelve
public import J2.Poles.WeightValue
public import J2.Orbit360.Trace

/-! # The five residue equations for the twelvefold point -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392
open Polynomial Residue Poles Cluster CommonRow
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V G W R H : Plane K} {f L A B : K[X]} {a b z w J v t : K} {i j k l n m : ℕ}

structure Trace (P Q : Plane K) (f : K[X]) (v : ℕ → K → K) : Prop where
  sum : ∀ i ≤ 4, (∑ z ∈ f.roots.toFinset, v i z) = 0
  value : ∀ i ≤ 4, ∀ z, f.IsRoot z →
    Value (center z P) (center z (y K ^ i*Q)) (3*f.rootMultiplicity z) 160 3 (v i z)

omit [CharZero K] in
theorem Twelve.trace (h : Twelve P Q f J) : ∃ v, Trace P Q f v := by
  have h₁ (i : ℕ) (hi : i ≤ 4) := AtIndex.root_sum (r := 3) (m := 12)
    (h.direct _ hi) (c := 1) (by rw [h.first,map_one,one_mul]) one_ne_zero
    h.monic h.degree (by decide) (by decide) (by decide)
  choose! v hs hv using h₁
  exact ⟨v,hs,hv⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Trace.base {v : ℕ → K → K} (ht : Trace P Q f v)
    (hz : f.IsRoot z) : Value (center z P) (center z Q) (3*f.rootMultiplicity z) 160 3 (v 0 z) := by
  simpa using ht.value 0 (by decide) z hz

theorem Trace.cube {v : ℕ → K → K} (ht : Trace P Q f v)
    (h : Twelve P Q f J) (hz : f.rootMultiplicity z = 1) :
    12*v 0 z^3*(eval z (derivative f))^4 = -J := by
  have hw := ht.base ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [hz]; decide))
  rw [hz] at hw
  have he := TwoHundred.contribution (h.chart hz (by decide))
    (α := 1) (β := 1) (by rw [h.first,map_one,one_mul]) (by rw [h.second,map_one,one_mul])
    h.equation hz hw
  linear_combination he/2

theorem Trace.weight {v : ℕ → K → K} (ht : Trace P Q f v)
    (h : Twelve P Q f J) (hz : f.rootMultiplicity z = 1) (hi : i ≤ 4) :
    v i z = z^i*v 0 z := by
  have h₁ := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity z by omega)

  have hv := ht.base h₁
  have hw := ht.value i hi z h₁
  rw [hz] at hv hw
  have he := (h.chart hz (by decide)).weight_value (a := 3) (b := 2)
    (by decide +kernel) (by decide) (by decide) (by decide) (by decide) hv hw
  simpa using he

structure SimpleTrace (f : K[X]) (J : K) (v : K → K) : Prop where
  sum : ∀ i ≤ 4, (∑ z ∈ f.roots.toFinset, z^i*v z) = 0
  cube : ∀ z ∈ f.roots.toFinset, 12*v z^3*(eval z (derivative f))^4 = -J

theorem Twelve.plain_trace (h : Twelve P Q f J) (hf : Orbit360.Pure f) :
    ∃ v, SimpleTrace f J v := by
  obtain ⟨v,ht⟩ := h.trace
  have hs (z : K) (hz : z ∈ f.roots.toFinset) : f.rootMultiplicity z = 1 :=
    le_antisymm (hf _) ((GD.root_mem h.monic.ne_zero).mp hz)
  refine ⟨v 0,fun i hi => ?_,fun z hz => ht.cube h (hs z hz)⟩
  rw [← ht.sum i hi]
  exact Finset.sum_congr rfl fun z hz => (ht.weight h (hs z hz) hi).symm



end J2.Fourteen392
