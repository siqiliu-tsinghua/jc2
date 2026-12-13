module

public import J2.GD.Jet.Support

/-! # Two-term recurrence for powers of a quadratic -/

@[expose] public section
noncomputable section
namespace J2.GD.Jet
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {m n q : ℕ} {f g : Polynomial K}

theorem first_coeff (h : Jet m n q f g) (hq : 1 < q) :
    (n:K)*g.coeff 1 = m*f.coeff 1 := by
  have ht := h.recurrence 1 hq
  rw [Finset.sum_range_one] at ht
  simpa [coeff_zero_eq_eval_zero,h.value] using ht

/-- The GD recurrence only needs the two preceding terms for a quadratic input. -/
theorem quadratic (h : Jet m n q f g) (hd : f.natDegree ≤ 2)
    (i : ℕ) (hi : i+2 < q) :
    (n:K)*(i+2)*g.coeff (i+2) =
      (m-n*(i+1))*f.coeff 1*g.coeff (i+1)+(2*m-n*i)*f.coeff 2*g.coeff i := by
  have ht := h.recurrence (i+2) hi
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 2 ≤ i+2))] at ht
  · simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      Nat.add_sub_cancel,show i+2-1 = i+1 by omega,Nat.cast_add,Nat.cast_zero,
      Nat.cast_one,Nat.cast_ofNat] at ht
    linear_combination ht
  intro j _ hj
  rw [Finset.mem_range] at hj
  rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < j+1 by omega),mul_zero,zero_mul]

end J2.GD.Jet
