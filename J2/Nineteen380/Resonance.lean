module

public import J2.Nineteen380.Step
public import J2.Nineteen380.Fourth
public import J2.Nineteen380.Fifth

/-! # The two exact jet obstructions -/

@[expose] public section
noncomputable section
namespace J2.Nineteen380
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {f g φ : K[X]} {s u a b x : K}

omit [CharZero K] in
theorem convolution (p q : K[X]) (n : ℕ) :
    (p*q).coeff n = ∑ i ∈ Finset.range (n+1), p.coeff i*q.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i*q.coeff j)]

open Fourth in
set_option maxHeartbeats 800000 in
theorem Window.excludeFourth (hr : Window f g φ s u a b) (hl : Relation φ x 4) : False := by
  have h₂ : φ.coeff 2 = 3*x^2/2 := by
    have he := hl 0 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,hr.base,hr.center] at he
    linear_combination -he/4
  have h₃ : φ.coeff 3 = -2*x^3 := by
    have he := hl 1 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_one,hr.center,h₂] at he
    linear_combination -he/3
  have h₅ : φ.coeff 5 = -8*x*φ.coeff 4/5 := by
    have he := hl 3 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at he
    linear_combination he/5
  let σ := fun i => if i = 2 then x else if i = 3 then φ.coeff 4 else f.coeff 6-4*x^6
  have hx : Check.value σ 2 = x := Check.value_prime σ (by decide)
  have hy : Check.value σ 3 = φ.coeff 4 := Check.value_prime σ (by decide)
  have hz : Check.value σ 5 = f.coeff 6-4*x^6 := Check.value_prime σ (by decide)
  have hp (n : ℕ) : Check.value σ (2^n) = x^n := by rw [Check.value_pow,hx]
  have x2 : Check.value σ 4 = x^2 := hp 2
  have x3 : Check.value σ 8 = x^3 := hp 3
  have x4 : Check.value σ 16 = x^4 := hp 4
  have x5 : Check.value σ 32 = x^5 := hp 5
  have x6 : Check.value σ 64 = x^6 := hp 6
  have xy : Check.value σ 6 = x*φ.coeff 4 := by rw [show 6 = 2*3 by decide,Check.value_mul,hx,hy]
  have hf (i : ℕ) : Check.eval σ (first i) = (↑(10:ℕ):K)^i*f.coeff i := by
    by_cases hi : i ≤ 6
    · interval_cases i
      all_goals
        try solve | norm_num [first,Check.eval,hz,x6]; ring
      all_goals rw [hr.square.coeff (by decide)]
      all_goals
        norm_num [first,Check.eval,Check.value_one,hy,xy,x2,x3,x4,x5,pow_two,convolution,
          Finset.sum_range_succ,hr.base,hr.center,h₂,h₃,h₅]
      all_goals ring
    have he : first i = [] := by
      unfold first
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
    rw [he,Check.eval,coeff_eq_zero_of_natDegree_lt (hr.df.trans_lt (by omega)),mul_zero]
  have hg : Check.Zeroes σ ((List.range 3).map fun i => second (16+i)) := by
    intro p hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have hi' := List.mem_range.mp hi
    rw [Check.scaled_eval (hr.jet.lower (by decide : 19 ≤ 20)) (by decide) hf rfl Fourth.recurrence _
      (by omega),coeff_eq_zero_of_natDegree_lt (hr.dg.trans_lt (by omega)),mul_zero]
  have he := hg.check forced
  change Check.eval σ [(3^7,1)] = 0 at he
  rw [Check.eval,Check.value_pow,hy,Check.eval,Int.cast_one,one_mul,add_zero] at he
  have h₄ := eq_zero_of_pow_eq_zero he
  apply hr.gap h₄
  simp [h₅,h₄]

open Fifth in
set_option maxHeartbeats 800000 in
theorem Window.excludeFifth (hr : Window f g φ s u a b) (hl : Relation φ x 5) (hu : x = u/s) : False := by
  have h₂ : φ.coeff 2 = x^2 := by
    have he := hl 0 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,hr.base,hr.center] at he
    linear_combination -he/6
  have h₃ : φ.coeff 3 = -2*x^3/3 := by
    have he := hl 1 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_one,hr.center,h₂] at he
    linear_combination -he/6
  have h₄ : φ.coeff 4 = 0 := by
    have he := hl 2 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at he
    linear_combination -he/4
  let σ := fun i => if i = 2 then x else if i = 3 then φ.coeff 5 else f.coeff 6-4*x^6/9
  have hx : Check.value σ 2 = x := Check.value_prime σ (by decide)
  have hy : Check.value σ 3 = φ.coeff 5 := Check.value_prime σ (by decide)
  have hz : Check.value σ 5 = f.coeff 6-4*x^6/9 := Check.value_prime σ (by decide)
  have hp (n : ℕ) : Check.value σ (2^n) = x^n := by rw [Check.value_pow,hx]
  have x2 : Check.value σ 4 = x^2 := hp 2
  have x3 : Check.value σ 8 = x^3 := hp 3
  have x4 : Check.value σ 16 = x^4 := hp 4
  have x5 : Check.value σ 32 = x^5 := hp 5
  have x6 : Check.value σ 64 = x^6 := hp 6
  have xy : Check.value σ 6 = x*φ.coeff 5 := by rw [show 6 = 2*3 by decide,Check.value_mul,hx,hy]
  have hf (i : ℕ) : Check.eval σ (first i) = (↑(6:ℕ):K)^i*f.coeff i := by
    by_cases hi : i ≤ 6
    · interval_cases i
      all_goals
        try solve | norm_num [first,Check.eval,hz,x6]; ring
      all_goals rw [hr.square.coeff (by decide)]
      all_goals
        norm_num [first,Check.eval,Check.value_one,hy,x2,x3,x4,x5,pow_two,convolution,
          Finset.sum_range_succ,hr.base,hr.center,h₂,h₃,h₄]
      all_goals ring
    have he : first i = [] := by
      unfold first
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
    rw [he,Check.eval,coeff_eq_zero_of_natDegree_lt (hr.df.trans_lt (by omega)),mul_zero]
  have hg : Check.Zeroes σ ((List.range 2).map fun i => second (16+i)) := by
    intro p hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have hi' := List.mem_range.mp hi
    rw [Check.scaled_eval (hr.jet.lower (by decide : 18 ≤ 20)) (by decide) hf rfl Fifth.recurrence _
      (by omega),coeff_eq_zero_of_natDegree_lt (hr.dg.trans_lt (by omega)),mul_zero]
  have he := hg.check forced
  change Check.eval σ [(6^4,1)] = 0 at he
  rw [Check.eval,Check.value_pow,xy,Check.eval,Int.cast_one,one_mul,add_zero] at he
  have hx' := (mul_eq_zero.mp (eq_zero_of_pow_eq_zero he)).resolve_right (hr.gap h₄)
  have hu' : u = 0 := (div_eq_zero_iff.mp (hu ▸ hx')).resolve_right hr.regular
  apply (hr.motion hu').2
  rw [hr.square.coeff (by decide)]
  norm_num [pow_two,convolution,Finset.sum_range_succ,hr.center,h₂,hx']

end J2.Nineteen380
