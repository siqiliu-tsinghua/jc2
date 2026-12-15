module

public import J2.EightCycles.Frobenius

/-! # The Frobenius moments separate all eight reduced residues -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Polynomial

variable {K ι : Type*} [Field K] {s : Finset ι} {a b : ι → K}

theorem sum_eval {P : K[X]} (hp : P.natDegree < 8)
    (h : ∀ k : ℕ, k < 8 → ∑ i ∈ s, b i*a i^k = 0) :
    ∑ i ∈ s, b i*P.eval (a i) = 0 := by
  simp_rw [eval_eq_sum_range' hp,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  simp_rw [mul_left_comm _ (P.coeff k),← Finset.mul_sum,h k (Finset.mem_range.mp hk),mul_zero]

theorem independent [CharP K 97] (hn : s.Nonempty) (hi : Set.InjOn a s)
    (ht : ∀ i ∈ s, (model K).IsRoot (a i))
    (hw : ∀ i ∈ s, b i^2*weight (model K) (a i) = 1) (hs : ∑ i ∈ s, b i = 0) : False := by
  classical
  obtain ⟨i,hI⟩ := hn
  obtain ⟨P,hp⟩ := dvd_iff_isRoot.mpr (ht i hI)
  have hu := hw i hI
  have he : b i*P.eval (a i) ≠ 0 := by
    rw [weight,hp,derivative_mul] at hu
    simp only [eval_add,eval_mul,derivative_sub,derivative_X,derivative_C,
      eval_sub,eval_C,eval_X,sub_zero,one_mul,sub_self,zero_mul,add_zero] at hu
    rw [Ne,mul_eq_zero]
    rintro (h|h) <;> simp [h] at hu
  have hd : P.natDegree < 8 := by
    have hb : (model K).natDegree ≤ 8 := by unfold model; compute_degree!
    rw [hp,natDegree_mul (X_sub_C_ne_zero _) (show P ≠ 0 by
      rintro rfl; simp at he),natDegree_X_sub_C] at hb
    omega
  have hh := sum_eval hd (moments ht hw hs)
  rw [Finset.sum_eq_single_of_mem i hI] at hh
  · exact he hh
  intro j hj hj'
  have hm := ht j hj
  rw [IsRoot,hp,eval_mul,eval_sub,eval_X,eval_C] at hm
  rw [(mul_eq_zero.mp hm).resolve_left
    (sub_ne_zero.mpr fun h => hj' (hi hj hI h)),mul_zero]

end J2.EightCycles
