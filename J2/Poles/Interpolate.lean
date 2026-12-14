module

public import J2.Poles.Nodes

/-! # Interpolation of consecutive vanishing residue moments -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial

open scoped Classical

variable {K : Type*} [Field K] {s : Finset K} {w : K → K} {z : K} {i r : ℕ}

def InitialMoments (s : Finset K) (w : K → K) (r : ℕ) : Prop :=
  ∀ j < r, (∑ z ∈ s, z^j*w z) = 0

def interp (s : Finset K) (w : K → K) (i : ℕ) : Polynomial K :=
  ∑ z ∈ s, C (z^i*w z) * nodes (s.erase z)

theorem interp_eval (hz : z ∈ s) :
    (interp s w 0).eval z = w z * (derivative (nodes s)).eval z := by
  rw [interp,eval_finsetSum,Finset.sum_eq_single_of_mem z hz]
  · simp [nodes_derivative hz]
  intro a _ hne
  rw [nodes_split (Finset.mem_erase.mpr ⟨hne.symm,hz⟩)]
  simp

theorem interp_step (hi : (∑ z ∈ s, z^i*w z) = 0) :
    X*interp s w i = interp s w (i+1) := by
  apply sub_eq_zero.mp
  trans C (∑ z ∈ s, z^i*w z)*nodes s
  · rw [interp,interp,Finset.mul_sum,← Finset.sum_sub_distrib,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [nodes_split hz,pow_succ,map_mul,map_mul,map_mul]
    ring
  rw [hi,map_zero,zero_mul]

theorem interp_shift (h : InitialMoments s w r) :
    X^r*interp s w 0 = interp s w r := by
  induction r with
  | zero => rw [pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih (fun j hj => h j (by omega)),interp_step (h n (by omega))]

theorem InitialMoments.interpolate (h : InitialMoments s w r)
    (hs : s.Nonempty) (hw : ∀ z ∈ s, w z ≠ 0) :
    ∃ A : Polynomial K, A.natDegree + r < s.card ∧
      ∀ z ∈ s, A.eval z = w z * (derivative (nodes s)).eval z := by
  refine ⟨interp s w 0,?_,fun _ hz => interp_eval hz⟩
  have hn : interp s w 0 ≠ 0 := by
    obtain ⟨z,hz⟩ := hs
    intro he
    have ht := interp_eval (w := w) hz
    rw [he,eval_zero] at ht
    exact mul_ne_zero (hw z hz) (nodes_simple hz) ht.symm
  have hd : (interp s w r).natDegree ≤ s.card-1 := by
    refine natDegree_sum_le_of_forall_le _ _ (fun z hz => ?_)
    apply (natDegree_C_mul_le _ _).trans
    rw [nodes_degree,Finset.card_erase_of_mem hz]
  rw [← interp_shift h,natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow] at hd
  have := Finset.card_pos.mpr hs
  omega

theorem nodes_ext {A B : Polynomial K} (hA : A.natDegree < s.card)
    (hB : B.natDegree < s.card) (he : ∀ z ∈ s, A.eval z = B.eval z) : A = B := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (A-B) (f := fun z : ↥s => z.val)
    Subtype.val_injective
  · intro z
    rw [eval_sub,he z z.property,sub_self]
  rw [Fintype.card_coe]
  exact (natDegree_sub_le _ _).trans_lt (max_lt hA hB)

end J2.Poles
