module

public import J2.Ninefold.Rank

/-! # Independence of all twenty-one linear equations -/

@[expose] public section
noncomputable section
namespace J2.Ninefold

open Check.LinearMod

variable {K : Type*} [Field K] {v : K} {e : ℕ → K} {i : ℕ}

def entries (v : K) (e : ℕ → K) : ℕ → K
  | 0 => v
  | j+1 => e (j+2)

def extra (v : K) (e : ℕ → K) :=
  -3000*v+270*e 5-10470*e 6+3300*e 7-22100*e 8+5600*e 9

theorem action_last (v : K) (e : ℕ → K) :
    action 21 (fun _ => last) (entries v e) 20 = extra v e := by
  norm_num [action,last,entries,extra,Finset.sum_range_succ]
  ring

theorem action_block (q : ℕ) (a : ℕ → ℤ) (v : K) (h₀ : e 0 = 0) (h₁ : e 1 = 0)
    (hi : 0 < i) (hi' : i ≤ 21) :
    (∑ j ∈ Finset.range 21, (block q a i j:K)*entries v e j) = lin q a v e i := by
  have hh : (∑ j ∈ Finset.range (i+1), (a j:K)*e (i-j)) =
      ∑ j ∈ Finset.range i, (a (i-(j+1)):K)*e (j+1) := by
    rw [← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    have ht : (∑ j ∈ Finset.range (i+1), (a (i-j):K)*e (i-(i-j))) =
        ∑ j ∈ Finset.range (i+1), (a (i-j):K)*e j :=
      Finset.sum_congr rfl (fun j hj => by rw [Nat.sub_sub_self (Nat.le_of_lt_succ
        (Finset.mem_range.mp hj))])
    rw [ht,Finset.sum_range_succ',h₀,mul_zero,add_zero]
  rw [lin,hh,Finset.mul_sum,← Finset.sum_subset (Finset.range_mono hi') (by
    intro j hj hji
    rw [block]
    have hx : i ≤ j := Nat.le_of_not_lt (mt Finset.mem_range.mpr hji)
    rw [ite_eq_right (by omega : j ≠ 0),ite_eq_right (not_lt.mpr hx),Int.cast_zero,zero_mul])]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hi),add_comm]
  simp only [block,ite_true,entries]
  congr 1
  symm
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hi),zero_add,h₁,mul_zero,
    mul_zero,add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hn,hj'⟩ := Finset.mem_erase.mp hj
  rw [ite_eq_right hn,ite_eq_left (Finset.mem_range.mp hj'),Int.cast_mul,Int.cast_natCast,
    mul_assoc]
  cases j with
  | zero => contradiction
  | succ n => rfl

theorem full_rank [CharP K 11] (h₀ : e 0 = 0) (h₁ : e 1 = 0)
    (hs : ∀ i : ℕ, 10 ≤ i → i < 22 → lin 2 kFive v e i = 0)
    (hc : ∀ i : ℕ, 14 ≤ i → i < 22 → lin 3 square v e i = 0)
    (he : extra v e = 0) :
    v = 0 ∧ ∀ i : ℕ, i < 22 → e i = 0 := by
  have ht : ∀ i < 21, action 21 matrix (entries v e) i = 0 := by
    intro i hi
    by_cases hl : i < 12
    · simp only [action,matrix,ite_eq_left hl]
      rw [action_block _ _ _ h₀ h₁ (by omega) (by omega),hs _ (by omega) (by omega)]
    by_cases hm : i < 20
    · simp only [action,matrix,ite_eq_right hl,ite_eq_left hm]
      rw [action_block _ _ _ h₀ h₁ (by omega) (by omega),hc _ (by omega) (by omega)]
    have hh : i = 20 := by omega
    subst i
    exact (action_last v e).trans he
  have hv := Ninefold.injective ht
  refine ⟨hv 0 (by decide),?_⟩
  rintro (_|_|i) hi
  · exact h₀
  · exact h₁
  exact hv (i+1) (by omega)

end J2.Ninefold
