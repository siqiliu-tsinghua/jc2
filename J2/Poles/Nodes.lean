module

public import J2.Poles.DoubleReduction
public import J2.Poles.Cancel
public import J2.Opposite.Masses

/-! # Root groups of fixed multiplicity and their local amplitudes -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

open scoped Classical

variable {K : Type*} [Field K] {s : Finset K} {z : K} {f L : Polynomial K} {k : ℕ}

def nodes (s : Finset K) := ∏ a ∈ s, (X-C a)

def group (f : Polynomial K) (k : ℕ) := f.roots.toFinset.filter (fun z => f.rootMultiplicity z = k)

theorem mem_group (hk : 0 < k) : z ∈ group f k ↔ f.rootMultiplicity z = k := by
  by_cases hn : f = 0
  · simp [hn,group,hk.ne]
  rw [group,Finset.mem_filter,GD.root_mem hn,and_iff_right_of_imp (fun h => by omega)]

theorem nodes_monic (s : Finset K) : (nodes s).Monic := monic_prod_X_sub_C id s

theorem nodes_degree (s : Finset K) : (nodes s).natDegree = s.card := by
  rw [nodes,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C i)]
  simp

theorem nodes_split (hz : z ∈ s) : nodes s = (X-C z)*nodes (s.erase z) :=
  (Finset.mul_prod_erase s (fun i => X-C i) hz).symm

theorem nodes_eval (hz : z ∉ s) : (nodes s).eval z ≠ 0 := by
  rw [nodes,eval_prod]
  refine Finset.prod_ne_zero_iff.mpr (fun t ht => ?_)
  rw [eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (by rintro rfl; contradiction)

theorem nodes_derivative (hz : z ∈ s) :
    (derivative (nodes s)).eval z = (nodes (s.erase z)).eval z := by
  rw [nodes_split hz,derivative_mul]
  simp

theorem nodes_simple (hz : z ∈ s) : (derivative (nodes s)).eval z ≠ 0 := by
  rw [nodes_derivative hz]
  exact nodes_eval (Finset.notMem_erase _ _)

theorem nodes_order (s : Finset K) (z : K) :
    (nodes s).rootMultiplicity z = if z ∈ s then 1 else 0 := by
  split
  · rename_i hz
    rw [nodes_split hz,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) (nodes_monic _).ne_zero),
      rootMultiplicity_X_sub_C,ite_eq_left rfl,rootMultiplicity_eq_zero
        (nodes_eval (Finset.notMem_erase _ _)),add_zero]
  · exact rootMultiplicity_eq_zero (nodes_eval ‹_›)

theorem group_factor [IsAlgClosed K] (hf : f.Monic) (hk : 0 < k) :
    ∃ M : Polynomial K, M.Monic ∧ f = nodes (group f k)^k*M ∧
      ∀ z, M.rootMultiplicity z = if f.rootMultiplicity z = k then 0 else f.rootMultiplicity z := by
  have ht := (nodes_monic (group f k)).pow k
  have hd : nodes (group f k)^k ∣ f := by
    apply NinetyNine.Eight.dvd_orders ht.ne_zero
    intro z
    simp only [order_pow (nodes_monic _).ne_zero,nodes_order,mem_group hk]
    split <;> simp_all only [mul_one,mul_zero,le_refl,zero_le]
  obtain ⟨M,hM⟩ := hd
  have hm := ht.of_mul_monic_left (show (_*M).Monic by rwa [← hM])
  refine ⟨M,hm,hM,fun z => ?_⟩
  have he : f.rootMultiplicity z = k*(if f.rootMultiplicity z = k then 1 else 0) +
      M.rootMultiplicity z := by
    conv_lhs =>
      rw [hM,rootMultiplicity_mul (ht.mul hm).ne_zero,order_pow (nodes_monic _).ne_zero]
      simp only [nodes_order,mem_group hk]
  by_cases hn : f.rootMultiplicity z = k
  · rw [ite_eq_left hn]
    rw [ite_eq_left hn,mul_one,hn] at he
    exact Nat.add_left_cancel ((Nat.add_zero k).trans he).symm
  · rw [ite_eq_right hn]
    rw [ite_eq_right hn,mul_zero,zero_add] at he
    exact he.symm

theorem nodes_amplitude (hz : z ∈ s) (h : f = nodes s^k*L) :
    amplitude f k z = ((derivative (nodes s)).eval z)^k * L.eval z := by
  rw [nodes_derivative hz]
  rw [nodes_split hz,mul_pow,mul_assoc] at h
  rw [amplitude_factor h,eval_mul,eval_pow]

end J2.Poles
