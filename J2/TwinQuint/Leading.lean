module

public import J2.TwinQuint.Factors

/-! # Nonvanishing of the leading coefficient before dividing -/

@[expose] public section
noncomputable section
namespace J2.TwinQuint
open Polynomial Check

variable {K : Type*} [Field K] [CharZero K]
    {A B R S L W N : K[X]} {j s u g : K} {σ : ℕ → K}

open Elim

namespace Elim

omit [CharZero K] in
theorem cut (h : Holds σ db27) : Holds σ top ∧ Holds σ db23 := by
  have he : Holds σ (top ++ db23) := h
  exact ⟨fun f hf => he f (List.mem_append_left _ hf),
    fun f hf => he f (List.mem_append_right _ hf)⟩

private theorem factor_zero {x m d : ℕ} {p : Check.Sum}
    (he : Check.eval σ (form (x,d,times (m,1) p)) = 0)
    (hd : d ≠ 0) (hm : value σ m = 0) : value σ x = 0 := by
  rw [eval_form,eval_times,hm,mul_zero,zero_mul,zero_sub,neg_eq_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hd)

theorem lower (h : Holds σ top) (hm : value σ (label 30) = 0)
    (i : ℕ) (hi : i ≤ 4) : value σ (label (26+i)) = 0 := by
  interval_cases i
  · exact factor_zero (h fact26 List.mem_cons_self) (by decide) hm
  · exact factor_zero (h fact27 (List.mem_cons_of_mem _ List.mem_cons_self)) (by decide) hm
  · exact factor_zero (h fact28 (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))) (by decide) hm
  · exact factor_zero (h fact29 (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (by decide) hm
  · exact hm

theorem numerator (h : Holds σ db23) (hn : value σ (label 30) ≠ 0) :
    Check.eval σ num30 ≠ 0 := by
  have he := h fact30 List.mem_cons_self
  rw [fact30,eval_form,sub_eq_zero] at he
  rw [he]
  exact mul_ne_zero (by norm_num) hn

end Elim

theorem Recorded.leading (h : Recorded σ A R S L W N s g u) (hw : W.natDegree ≤ 4)
    (hz : W ≠ 0) (ht : Holds σ top) : value σ (label 30) ≠ 0 := by
  intro hm
  apply hz
  ext i
  rw [coeff_zero]
  by_cases hi : i ≤ 4
  · rw [← h.coeff i hi,lower ht hm i hi]
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hw (not_le.mp hi))

end J2.TwinQuint
