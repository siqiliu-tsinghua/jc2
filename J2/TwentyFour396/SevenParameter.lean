module

public import J2.TwentyFour396.SevenRead
public import J2.TwentyFour396.SevenPowers

/-! # Parameterization of the five required cube-root coefficients -/

@[expose] public section
namespace J2.TwentyFour396.Seven
open Check Packed Polynomial

variable {K : Type*} [Field K] {σ τ : ℕ → K} {F G Y : K[X]}

private theorem same_digits {k : ℕ} (h : value σ k = value τ k) (n a : ℕ) :
    Check.eval σ (digits k n a) = Check.eval τ (digits k n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [digits]
    split
    · rfl
    rw [eval_emit,eval_emit,eval_times,eval_times,h,value_one,value_one,ih]

variable [CharP K 43]

theorem parameter (h : Plate F G Y) (hf : F.coeff 1 = 1) (hσ : σ 3 = F.coeff 2) :
    Check.eval σ (digits 3 64 relation) = 0 ∧
    ∀ i, 0 < i → i < 6 → Check.eval σ (digits 3 64 (cube i)) = Y.coeff i := by
  have ht := table (top h) (one h hf)
  have hh : value σ 3 = value (point F) 3 := by
    rw [value_prime _ (by decide),value_prime _ (by decide),hσ]
    rfl
  refine ⟨(same_digits hh ..).trans (ht _ (by simp [outputs])),?_⟩
  intro i hi hi'
  have hm : result i ∈ outputs := by interval_cases i <;> simp [outputs]
  have he := ht _ hm
  rw [result,Check.eval_add,eval_times,value_one,root h hf i hi',Int.cast_neg,Int.cast_one,
    mul_one,neg_mul,one_mul,← sub_eq_add_neg,sub_eq_zero] at he
  exact (same_digits hh ..).trans he

end J2.TwentyFour396.Seven
