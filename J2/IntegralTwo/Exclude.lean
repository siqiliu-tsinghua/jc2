module

public import J2.IntegralTwo.Step
public import J2.IntegralTwo.Five
public import J2.IntegralTwo.Six
public import J2.IntegralTwo.Seven

/-! # Applying the three exact recurrence certificates at the integral crossing -/

@[expose] public section
noncomputable section
namespace J2.IntegralTwo
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {f g φ : K[X]} {s u a b x : K}

omit [CharZero K] in
theorem convolution (p q : K[X]) (n : ℕ) :
    (p*q).coeff n = ∑ i ∈ Finset.range (n+1), p.coeff i*q.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i*q.coeff j)]

open Five in
set_option maxHeartbeats 1200000 in
theorem Window.excludeFive (hr : Window f g φ s u a b) (hl : Relation φ x 5) : False := by
  have h₂ : φ.coeff 2 = 2*x^2 := by
    have he := hl 0 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,hr.base,hr.center] at he
    linear_combination -he/6
  have h₃ : φ.coeff 3 = -8*x^3/3 := by
    have he := hl 1 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,hr.center,h₂] at he
    linear_combination -he/6
  have h₄ : φ.coeff 4 = 5*x^4 := by
    have he := hl 2 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,h₂,h₃] at he
    linear_combination -he/4
  have h₆ : φ.coeff 6 = -5*x*φ.coeff 5/3 := by
    have he := hl 4 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,h₄] at he
    linear_combination he/6
  have h₇ : φ.coeff 7 = 19*x^2*φ.coeff 5/7 := by
    have he := hl 5 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,h₆] at he
    linear_combination he/14
  let σ := fun i => if i = 2 then x else if i = 3 then φ.coeff 5 else f.coeff 8-(5*x^4)^2
  have hx : Check.value σ 2 = x := Check.value_prime σ (by decide)
  have hy : Check.value σ 3 = φ.coeff 5 := Check.value_prime σ (by decide)
  have hz : Check.value σ 5 = f.coeff 8-(5*x^4)^2 := Check.value_prime σ (by decide)
  have hp (n : ℕ) : Check.value σ (2^n) = x^n := by rw [Check.value_pow,hx]
  have x2 : Check.value σ 4 = x^2 := hp 2
  have x3 : Check.value σ 8 = x^3 := hp 3
  have x4 : Check.value σ 16 = x^4 := hp 4
  have x5 : Check.value σ 32 = x^5 := hp 5
  have x6 : Check.value σ 64 = x^6 := hp 6
  have x7 : Check.value σ 128 = x^7 := hp 7
  have x8 : Check.value σ 256 = x^8 := hp 8
  have xy : Check.value σ 6 = x*φ.coeff 5 := by rw [show 6 = 2*3 by decide,Check.value_mul,hx,hy]
  have xy' : Check.value σ 12 = x^2*φ.coeff 5 := by rw [show 12 = 4*3 by decide,Check.value_mul,x2,hy]
  have hf (i : ℕ) : Check.eval σ (first i) = (↑(42:ℕ):K)^i*f.coeff i := by
    by_cases hi : i ≤ 8
    · interval_cases i
      all_goals
        try solve | norm_num [first,Check.eval,hz,x8]; ring
      all_goals rw [hr.square.coeff (by decide)]
      all_goals
        norm_num [first,Check.eval,Check.value_one,hy,hz,xy,xy',
          x2,x3,x4,x5,x6,x7,x8,pow_two,convolution,Finset.sum_range_succ,
          hr.base,hr.center,h₂,h₃,h₄,h₆,h₇]
      all_goals ring
    have he : first i = [] := by
      unfold first
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
    rw [he,Check.eval,coeff_eq_zero_of_natDegree_lt (hr.df.trans_lt (by omega)),mul_zero]
  have hg : Check.Zeroes σ ((List.range 5).map fun i => second (21+i)) := by
    intro p hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have hi' := List.mem_range.mp hi
    rw [Check.scaled_eval (hr.jet.lower (by decide : 26 ≤ 27)) (by decide) hf rfl Five.recurrence _
      (by omega),coeff_eq_zero_of_natDegree_lt (hr.dg.trans_lt (by omega)),mul_zero]
  have he := hg.check forced
  change Check.eval σ [(3^6,1)] = 0 at he
  rw [Check.eval,Check.value_pow,hy,Check.eval,Int.cast_one,one_mul,add_zero] at he
  have h₅ := eq_zero_of_pow_eq_zero he
  apply hr.gap <;> simp [h₅,h₆,h₇]

open Six in
set_option maxHeartbeats 1200000 in
theorem Window.excludeSix (hr : Window f g φ s u a b) (hl : Relation φ x 6) : False := by
  have h₂ : φ.coeff 2 = 3*x^2/2 := by
    have he := hl 0 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,hr.base,hr.center] at he
    linear_combination -he/8
  have h₃ : φ.coeff 3 = -4*x^3/3 := by
    have he := hl 1 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,hr.center,h₂] at he
    linear_combination -he/9
  have h₄ : φ.coeff 4 = 11*x^4/8 := by
    have he := hl 2 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,h₂,h₃] at he
    linear_combination -he/8
  have h₅ : φ.coeff 5 = 0 := by
    have he := hl 3 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,h₃,h₄] at he
    linear_combination -he/5
  have h₇ : φ.coeff 7 = -24*x*φ.coeff 6/7 := by
    have he := hl 5 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,h₅] at he
    linear_combination he/7
  let σ := fun i => if i = 2 then x else if i = 3 then φ.coeff 6 else f.coeff 8-(11*x^4/8)^2
  have hx : Check.value σ 2 = x := Check.value_prime σ (by decide)
  have hy : Check.value σ 3 = φ.coeff 6 := Check.value_prime σ (by decide)
  have hz : Check.value σ 5 = f.coeff 8-(11*x^4/8)^2 := Check.value_prime σ (by decide)
  have hp (n : ℕ) : Check.value σ (2^n) = x^n := by rw [Check.value_pow,hx]
  have x2 : Check.value σ 4 = x^2 := hp 2
  have x3 : Check.value σ 8 = x^3 := hp 3
  have x4 : Check.value σ 16 = x^4 := hp 4
  have x5 : Check.value σ 32 = x^5 := hp 5
  have x6 : Check.value σ 64 = x^6 := hp 6
  have x7 : Check.value σ 128 = x^7 := hp 7
  have x8 : Check.value σ 256 = x^8 := hp 8
  have xy : Check.value σ 6 = x*φ.coeff 6 := by rw [show 6 = 2*3 by decide,Check.value_mul,hx,hy]
  have hf (i : ℕ) : Check.eval σ (first i) = (↑(42:ℕ):K)^i*f.coeff i := by
    by_cases hi : i ≤ 8
    · interval_cases i
      all_goals
        try solve | norm_num [first,Check.eval,hz,x8]; ring
      all_goals rw [hr.square.coeff (by decide)]
      all_goals
        norm_num [first,Check.eval,Check.value_one,hy,hz,xy,
          x2,x3,x4,x5,x6,x7,x8,pow_two,convolution,Finset.sum_range_succ,
          hr.base,hr.center,h₂,h₃,h₄,h₅,h₇]
      all_goals ring
    have he : first i = [] := by
      unfold first
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
    rw [he,Check.eval,coeff_eq_zero_of_natDegree_lt (hr.df.trans_lt (by omega)),mul_zero]
  have hg : Check.Zeroes σ ((List.range 4).map fun i => second (21+i)) := by
    intro p hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have hi' := List.mem_range.mp hi
    rw [Check.scaled_eval (hr.jet.lower (by decide : 25 ≤ 27)) (by decide) hf rfl Six.recurrence _
      (by omega),coeff_eq_zero_of_natDegree_lt (hr.dg.trans_lt (by omega)),mul_zero]
  have he := hg.check forced
  change Check.eval σ [(3^5,1)] = 0 at he
  rw [Check.eval,Check.value_pow,hy,Check.eval,Int.cast_one,one_mul,add_zero] at he
  have h₆ := eq_zero_of_pow_eq_zero he
  apply hr.gap <;> simp [h₅,h₆,h₇]

open Seven in
set_option maxHeartbeats 1200000 in
theorem Window.excludeSeven (hr : Window f g φ s u a b) (hl : Relation φ x 7) : False := by
  have h₂ : φ.coeff 2 = 6*x^2/5 := by
    have he := hl 0 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,hr.base,hr.center] at he
    linear_combination -he/10
  have h₃ : φ.coeff 3 = -4*x^3/5 := by
    have he := hl 1 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,hr.center,h₂] at he
    linear_combination -he/12
  have h₄ : φ.coeff 4 = 3*x^4/5 := by
    have he := hl 2 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,h₂,h₃] at he
    linear_combination -he/12
  have h₅ : φ.coeff 5 = 0 := by
    have he := hl 3 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,h₃,h₄] at he
    linear_combination -he/10
  have h₆ : φ.coeff 6 = 0 := by
    have he := hl 4 (by decide)
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,h₄,h₅] at he
    linear_combination -he/6
  let σ := fun i => if i = 2 then x else if i = 3 then φ.coeff 7 else f.coeff 8-(3*x^4/5)^2
  have hx : Check.value σ 2 = x := Check.value_prime σ (by decide)
  have hy : Check.value σ 3 = φ.coeff 7 := Check.value_prime σ (by decide)
  have hz : Check.value σ 5 = f.coeff 8-(3*x^4/5)^2 := Check.value_prime σ (by decide)
  have hp (n : ℕ) : Check.value σ (2^n) = x^n := by rw [Check.value_pow,hx]
  have x2 : Check.value σ 4 = x^2 := hp 2
  have x3 : Check.value σ 8 = x^3 := hp 3
  have x4 : Check.value σ 16 = x^4 := hp 4
  have x5 : Check.value σ 32 = x^5 := hp 5
  have x6 : Check.value σ 64 = x^6 := hp 6
  have x7 : Check.value σ 128 = x^7 := hp 7
  have x8 : Check.value σ 256 = x^8 := hp 8
  have hf (i : ℕ) : Check.eval σ (first i) = (↑(10:ℕ):K)^i*f.coeff i := by
    by_cases hi : i ≤ 8
    · interval_cases i
      all_goals
        try solve | norm_num [first,Check.eval,hz,x8]; ring
      all_goals rw [hr.square.coeff (by decide)]
      all_goals
        norm_num [first,Check.eval,Check.value_one,hy,hz,
          x2,x3,x4,x5,x6,x7,x8,pow_two,convolution,Finset.sum_range_succ,
          hr.base,hr.center,h₂,h₃,h₄,h₅,h₆]
      all_goals ring
    have he : first i = [] := by
      unfold first
      rw [List.getElem?_eq_none (by simp; omega)]
      rfl
    rw [he,Check.eval,coeff_eq_zero_of_natDegree_lt (hr.df.trans_lt (by omega)),mul_zero]
  have hg : Check.Zeroes σ ((List.range 1).map fun i => second (21+i)) := by
    intro p hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    have hi' := List.mem_range.mp hi
    rw [Check.scaled_eval (hr.jet.lower (by decide : 22 ≤ 27)) (by decide) hf rfl Seven.recurrence _
      (by omega),coeff_eq_zero_of_natDegree_lt (hr.dg.trans_lt (by omega)),mul_zero]
  have he := hg.check forced
  change Check.eval σ [(3^3,1)] = 0 at he
  rw [Check.eval,Check.value_pow,hy,Check.eval,Int.cast_one,one_mul,add_zero] at he
  have h₇ := eq_zero_of_pow_eq_zero he
  apply hr.gap <;> simp [h₅,h₆,h₇]

theorem Window.impossible (h : Window f g φ s u a b) : False := by
  rcases h.diagonal with ha|ha|ha
  · exact h.excludeFive (h.normal (by norm_num [ha] : a = ((5:ℕ)-4:K)*s^2))
  · exact h.excludeSix (h.normal (by norm_num [ha] : a = ((6:ℕ)-4:K)*s^2))
  exact h.excludeSeven (h.normal (by norm_num [ha] : a = ((7:ℕ)-4:K)*s^2))

end J2.IntegralTwo
