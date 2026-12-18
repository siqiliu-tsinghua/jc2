module

public import J2.Split360.Nine.Pull
public import J2.TwoRoots.Variation

/-! # The top two coefficients about the midpoint -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

structure Balanced (b : K) (n : ℕ) (p : K[X]) : Prop where
  short : p.natDegree ≤ n
  relation : 2*(p.reflect n).coeff 1+(n:K)*b*(p.reflect n).coeff 0=0

namespace Balanced

theorem next (h : Balanced b (n+1) p) :
    2*p.coeff n+((n:K)+1)*b*p.coeff (n+1)=0 := by
  simpa [coeff_reflect,revAt_le (by omega : 1≤n+1)] using h.relation

theorem zero (b : K) (n : ℕ) : Balanced b n 0 := by constructor <;> simp

theorem sum {ι : Type*} (S : Finset ι) (f : ι → K[X])
    (h : ∀ i ∈ S, Balanced b n (f i)) : Balanced b n (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero b n
  | @insert i S hS ih =>
    rw [Finset.sum_insert hS]
    have he := h i (Finset.mem_insert_self ..)
    have ht := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨(natDegree_add_le ..).trans (max_le he.short ht.short),?_⟩
    rw [reflect_add,coeff_add,coeff_add]
    linear_combination he.relation + ht.relation

theorem mul (h : Balanced b m p) (g' : Balanced b n q) : Balanced b (m+n) (p*q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.short g'.short),?_⟩
  rw [reflect_mul _ _ h.short g'.short,TwoRoots.coeff_one_mul,mul_coeff_zero,Nat.cast_add]
  linear_combination (q.reflect n).coeff 0*h.relation + (p.reflect m).coeff 0*g'.relation

theorem Cst (b c : K) : Balanced b 0 (C c) := by
  constructor
  · simp
  · simp [reflect_C]

theorem span (b : K) : Balanced b 2 (pair b) := by
  refine ⟨(pair_deg b).le,?_⟩
  rw [coeff_reflect,coeff_reflect,revAt_zero,revAt_le (by decide : 1≤2)]
  norm_num [pair,coeff_X_mul,coeff_sub]

theorem line (b : K) : Balanced b 1 (2*X-C b) := by
  refine ⟨(natDegree_sub_le ..).trans (max_le ?_ (by simp)),?_⟩
  · exact natDegree_mul_le.trans (by simp)
  rw [coeff_reflect,coeff_reflect,revAt_zero,revAt_le (by decide : 1≤1)]
  norm_num [coeff_ofNat_mul,coeff_sub]
  ring

theorem times (h : Balanced b m p) (n : ℕ) : Balanced b (m*n) (p^n) := by
  induction n with
  | zero => simpa using Cst b 1
  | succ n ih => rw [Nat.mul_succ,pow_succ];exact ih.mul h

end Balanced

end J2.Split360.Nine
