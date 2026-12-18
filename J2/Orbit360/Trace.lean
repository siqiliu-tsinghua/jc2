module

public import J2.Orbit360.Octic
public import J2.TwoHundred.Contribution
public import J2.Residue.Linear
public import J2.Residue.RootSum

/-! # Three trace moments and the simple cubic law -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]}


variable {γ δ : K} [CharZero K] [IsAlgClosed K]
open scoped Classical

structure Trace (P Q : Plane K) (f : K[X]) (γ δ : K) (v : ℕ → K → K) : Prop where
  sum : ∀ i ≤ 2, (∑ z ∈ f.roots.toFinset, v i z) = 0
  value : ∀ i ≤ 2, ∀ z, f.IsRoot z →
    Value (center z P) (center z (test γ δ ^ i*Q)) (3*f.rootMultiplicity z) 160 3 (v i z)

omit [CharZero K] in
theorem Octic.trace (h : Octic P Q f J γ δ) : ∃ v, Trace P Q f γ δ v := by
  have h₁ (i : ℕ) (hi : i ≤ 2) := AtIndex.root_sum (r := 3) (m := 8)
    (h.direct _ hi) (c := 1) (by rw [h.first,map_one,one_mul]) one_ne_zero
    h.monic h.degree (by decide) (by decide) (by decide)
  choose! v hs hv using h₁
  exact ⟨v,hs,hv⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Trace.base {v : ℕ → K → K} (ht : Trace P Q f γ δ v)
    (hz : f.IsRoot z) : Value (center z P) (center z Q) (3*f.rootMultiplicity z) 160 3 (v 0 z) := by
  simpa using ht.value 0 (by decide) z hz

theorem Trace.cube {v : ℕ → K → K} (ht : Trace P Q f γ δ v)
    (h : Octic P Q f J γ δ) (hz : f.rootMultiplicity z = 1) :
    12*v 0 z^3*(eval z (derivative f))^4 = -J := by
  have hw := ht.base ((rootMultiplicity_pos h.monic.ne_zero).mp (by rw [hz]; decide))
  rw [hz] at hw
  have he := TwoHundred.contribution (h.chart hz (by decide))
    (α := 1) (β := 1) (by rw [h.first,map_one,one_mul]) (by rw [h.second,map_one,one_mul])
    h.equation hz hw
  linear_combination he/2

theorem Trace.weight {v : ℕ → K → K} (ht : Trace P Q f γ δ v)
    (h : Octic P Q f J γ δ) (hz : f.rootMultiplicity z = 1) (hi : i ≤ 2) :
    v i z = z^i*v 0 z := by
  have h₁ := (rootMultiplicity_pos h.monic.ne_zero).mp (show 0 < f.rootMultiplicity z by omega)
  have hh := (ht.value i hi z h₁).add ((ht.base h₁).pad (-(z^i)) 0)
  rw [hz,pow_zero,one_mul,map_mul,← add_mul,neg_mul,← sub_eq_add_neg,← pow_one (center z Q)] at hh
  obtain ⟨U,V,path,g,t⟩ := TwoHundred.single (h.chart hz (by decide))
  have hd := g.first.column_degree t.ap t.bp t.first
  obtain ⟨R,hR,hr,hdv⟩ := DoubleSix.read hh (by decide) path t.ap t.bp t.first t.second
    (by decide) (by decide) hd
  apply sub_eq_zero.mp
  refine DoubleSix.mute hd (by decide) hR hr hdv ?_
  rw [map_add,border_C,border_center,map_pow,test,map_add,map_mul,map_mul,map_pow,
    border_x,border_y]
  simp

structure SimpleTrace (f : K[X]) (J : K) (v : K → K) : Prop where
  sum : ∀ i ≤ 2, (∑ z ∈ f.roots.toFinset, z^i*v z) = 0
  cube : ∀ z ∈ f.roots.toFinset, 12*v z^3*(eval z (derivative f))^4 = -J

theorem Octic.plain_trace (h : Octic P Q f J γ δ) (hf : Pure f) :
    ∃ v, SimpleTrace f J v := by
  obtain ⟨v,ht⟩ := h.trace
  have hs (z : K) (hz : z ∈ f.roots.toFinset) : f.rootMultiplicity z = 1 :=
    le_antisymm (hf _) ((GD.root_mem h.monic.ne_zero).mp hz)
  refine ⟨v 0,fun i hi => ?_,fun z hz => ht.cube h (hs z hz)⟩
  rw [← ht.sum i hi]
  exact Finset.sum_congr rfl fun z hz => (ht.weight h (hs z hz) hi).symm

end J2.Orbit360
