module

public import J2.Fold.Rows

/-! # The two extreme coefficients force six empty rows and columns -/

@[expose] public section
noncomputable section
namespace J2.FiveTable
open Fold

variable {K : Type*} [Field K] [CharZero K] {F G : Series K} {m k a : ℕ}

private theorem endpoint (hf : F a 0 ≠ 0) (hg : G k m ≠ 0)
    (hr : Fold.row F G (coeffs (jacWeight 8 24)) (k+a) m = 0)
    (hl : ∀ i j, i ≤ k+a → j < m → G i j = 0)
    (ht : ∀ i, i ≤ k+a → F i 0 ≠ 0 → G (k+a-i) m ≠ 0 → i = a) :
    (8:ℤ)*(24-k)+((m:ℤ)-24)*(8-a) = 0 := by
  have hh {i j : ℕ} (hi : i ≤ k+a) (hj : j ≤ m) (hn :
      coeffs (jacWeight 8 24) i j (k+a-i) (m-j) * F i j * G (k+a-i) (m-j) ≠ 0) :
      i = a ∧ j = 0 := by
    have hv := right_ne_zero_of_mul hn
    have hz : j = 0 := by
      by_contra ht
      exact hv (hl _ _ (Nat.sub_le _ _) (by omega))
    subst j
    exact ⟨ht _ hi (right_ne_zero_of_mul (left_ne_zero_of_mul hn)) hv,rfl⟩
  rw [Fold.row,Finset.sum_eq_single_of_mem a (Finset.mem_range.mpr (by omega)),
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))] at hr
  · rw [Nat.add_sub_cancel,Nat.sub_zero] at hr
    have he := (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right hg)).resolve_right hf
    apply Int.cast_injective (α := K)
    simpa [coeffs,jacWeight] using he
  · intro j hj hj'
    exact not_ne_iff.mp fun h => hj' (hh (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) h).2
  intro i hi hi'
  exact Finset.sum_eq_zero fun j hj => not_ne_iff.mp fun h =>
    hi' (hh (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) h).1

theorem corner (h₀ : F 0 0 ≠ 0) (h₆ : F 6 0 ≠ 0) (hf : ∀ i, 6 < i → F i 0 = 0)
    (hg : ∀ i j, 24 < i → G i j = 0) (hd : G 0 0 = 0) (ht : G 4 4 = 0)
    (hr : ∀ i j, i < 17 ∨ j < 6 → Fold.row F G (coeffs (jacWeight 8 24)) i j = 0) :
    ∀ k m, k < 6 ∨ m < 6 → G k m = 0 := by
  intro k m
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    intro hn
    by_cases hm : m = 0 ∨ m = 4 ∨ 6 ≤ m
    · induction k using Nat.strong_induction_on with
      | h k hk =>
        by_contra hg'
        have he := endpoint h₀ hg' (hr _ _ (by omega))
          (fun i j hi hj => ih _ hj i (by omega)) (by
            intro i hi _ ht
            by_contra h
            exact ht (hk _ (by omega) (by omega)))
        have hmk : m = k := by omega
        subst m
        rcases hm with rfl|rfl|h <;> first | contradiction | omega
    suffices ∀ d k, 24 < k+d → G k m = 0 from this 25 k (by omega)
    intro d
    induction d with
    | zero => exact fun i hi => hg i _ hi
    | succ d hk =>
      intro k hk'
      by_contra hg'
      have he := endpoint h₆ hg' (hr _ _ (by omega))
        (fun i j _ hj => ih _ hj i (by omega)) (by
          intro i hi hv ht
          by_contra h
          have he : i ≤ 6 := le_of_not_gt fun hh => hv (hf _ hh)
          exact ht (hk _ (by omega)))
      omega

end J2.FiveTable
