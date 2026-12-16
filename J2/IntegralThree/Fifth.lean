module

public import J2.IntegralThree.Gaps
public import J2.IntegralAxis.Step

/-! # The fifth root coefficient cannot be the first term beyond the cubic part -/

@[expose] public section
noncomputable section
namespace J2.IntegralThree
open Polynomial IntegralAxis GD

variable {K : Type*} [Field K] [CharZero K]
    {f g φ A B F G H I M N T : Polynomial K} {j h s u v w a b c d : K}

omit [CharZero K] in
theorem convolution (p q : Polynomial K) (n : ℕ) :
    (p*q).coeff n = ∑ i ∈ Finset.range (n+1), p.coeff i*q.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i*q.coeff j)]

set_option maxHeartbeats 1500000 in
theorem no_fifth (hr : Root 3 f g φ) (hj : Jet 4 3 20 f g)
    (h₂ : φ.coeff 2 = 3*u^2) (h₃ : φ.coeff 3 = -8*u^3)
    (h₄ : φ.coeff 4 = 0) (h₆ : φ.coeff 6 = 0) : φ.coeff 5 = 0 := by
  let σ := fun i => if i = 2 then u else if i = 3 then φ.coeff 5 else
    if i = 5 then f.coeff 7 else if i = 7 then f.coeff 8 else f.coeff 9
  have a : Check.value σ 2 = u := Check.value_prime σ (by decide)
  have b : Check.value σ 3 = φ.coeff 5 := Check.value_prime σ (by decide)
  have l : Check.value σ 5 = f.coeff 7 := Check.value_prime σ (by decide)
  have t : Check.value σ 7 = f.coeff 8 := Check.value_prime σ (by decide)
  have v : Check.value σ 11 = f.coeff 9 := Check.value_prime σ (by decide)
  have hp (n : ℕ) : Check.value σ (2^n) = u^n := by rw [Check.value_pow,a]
  have a2 : Check.value σ 4 = u^2 := hp 2
  have a3 : Check.value σ 8 = u^3 := hp 3
  have a4 : Check.value σ 16 = u^4 := hp 4
  have a5 : Check.value σ 32 = u^5 := hp 5
  have a6 : Check.value σ 64 = u^6 := hp 6
  have hf (i : ℕ) : Check.eval σ (first i) = (↑(3:ℕ):K)^i*f.coeff i := by
    by_cases hi : i ≤ 9
    · interval_cases i
      all_goals
        try solve | norm_num [first,Check.eval,l,t,v]
      all_goals rw [hr.cube.coeff (by decide)]
      all_goals
        norm_num [first,Check.eval,Check.value_one,b,l,t,v,
          a2,a3,a4,a5,a6,pow_succ,convolution,Finset.sum_range_succ,
          hr.base,hr.center,h₂,h₃,h₄,h₆]
      all_goals ring
    have he : first i = [] := by
      unfold first
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
    rw [he,Check.eval,coeff_eq_zero_of_natDegree_lt (hr.df.trans_lt (by omega)),mul_zero]
  have hg : Check.Zeroes σ ((List.range 6).map fun i => second (13+i)) := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have hi' := List.mem_range.mp hi
    rw [Check.scaled_eval (hj.lower (by decide : 19 ≤ 20)) (by decide) hf rfl recurrence _
      (by omega),coeff_eq_zero_of_natDegree_lt (hr.dg.trans_lt (by omega)),mul_zero]
  have he := hg.check fifth
  change Check.eval σ [(3^5,1)] = 0 at he
  rw [Check.eval,Check.value_pow,b,Check.eval,Int.cast_one,one_mul,add_zero] at he
  exact eq_zero_of_pow_eq_zero he

end J2.IntegralThree
