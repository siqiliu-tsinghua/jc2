module

public import J2.TwoForty.Triple.Parts
public import J2.TwoForty.Triple.Linear

/-! # Recovering the two tested coefficients from the high-degree terms -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial

variable {K : Type*} [Field K] {U : Polynomial K}
    {a b a0 a2 a4 a6 a8 a10 b1 b3 b5 b7 b9 b11 b13 : K}

theorem read_one
    (h : (X*f1 b1 b5 b9-e1 a2 a6*part1 a-leadE a b*U).natDegree ≤ 7)
    (hc : U.coeff 1 = 0) : b9-a6 = 0 := by
  rw [x_term] at h
  have he : U = term 1 (b9-a6) := by
    apply part_unique (m := 8) (h.trans (by decide)) _ (by rw [leadE_degree];decide)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [leadE,part1,f1,e1,mul_add,add_mul,term_mul,coeff_add,coeff_sub,
      term_coeff,Nat.reduceAdd]
    by_cases h10 : i = 10
    · subst i; norm_num
    simp only [ite_eq_right (by omega : i ≠ 2),ite_eq_right (by omega : i ≠ 6),
      ite_eq_right h10]
    ring
  simpa [he,term_coeff] using hc

theorem read_three
    (h : (X*f3 b3 b7 b11-e3 a0 a4 a8*part1 a-leadE a b*U).natDegree ≤ 7) :
    -a4+2*a8*a-3*b11*a+b7 = 0 := by
  rw [x_term] at h
  have he : U = term 3 (b11-a8) := by
    apply part_unique (m := 8) (h.trans (by decide)) _ (by rw [leadE_degree];decide)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [leadE,part1,f3,e3,mul_add,add_mul,term_mul,coeff_add,coeff_sub,
      term_coeff,Nat.reduceAdd]
    by_cases h12 : i = 12
    · subst i; norm_num
    simp only [ite_eq_right (by omega : i ≠ 0),ite_eq_right (by omega : i ≠ 4),
      ite_eq_right (by omega : i ≠ 8),ite_eq_right h12]
    ring
  have hh := coeff_eq_zero_of_natDegree_lt (h.trans_lt (by decide : 7 < 8))
  simp only [he,leadE,part1,e3,f3,mul_add,add_mul,term_mul,coeff_add,coeff_sub,term_coeff] at hh
  norm_num at hh
  linear_combination hh

theorem read_five
    (h : (X*f5 b1 b5 b9 b13-e5 a2 a6 a10*part1 a-leadE a b*U).natDegree ≤ 8)
    (hc : U.coeff 1 = 0) : 2*a10*a-a6-3*b13*a+b9 = 0 := by
  rw [x_term] at h
  have he : U = term 5 (b13-a10)+term 1 (2*a10*a-a6-3*b13*a+b9) := by
    apply part_unique h _ (by rw [leadE_degree];decide)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [leadE,part1,f5,e5,mul_add,add_mul,term_mul,coeff_add,coeff_sub,
      term_coeff,Nat.reduceAdd]
    by_cases h10 : i = 10
    · subst i; norm_num; ring
    by_cases h14 : i = 14
    · subst i; norm_num
    simp only [ite_eq_right (by omega : i ≠ 2),ite_eq_right (by omega : i ≠ 6),
      ite_eq_right h10,ite_eq_right h14]
    ring
  simpa [he,term_coeff] using hc

set_option maxHeartbeats 2000000 in
theorem read_square
    (h : (X^2*(leadF a b*f5 b1 b5 b9 b13+leadF a b*f5 b1 b5 b9 b13)-
      (leadE a b*e5 a2 a6 a10+leadE a b*e5 a2 a6 a10)*part2 a b-(leadE a b)^2*U).natDegree ≤ 18)
    (hc : U.coeff 1 = 0) :
    -2*(a10*a^2-a10*b+a2-a6*a-3*b13*a^2+2*b13*b-b5+2*b9*a) = 0 := by
  rw [xx_term,pow_two] at h
  let D := -2*(a10*a^2-a10*b+a2-a6*a-3*b13*a^2+2*b13*b-b5+2*b9*a)
  let T := term 9 (2*b13-2*a10)+term 5 (2*a10*a-2*a6-4*b13*a+2*b9)+term 1 D
  have hh : (term 2 1*(leadF a b*f5 b1 b5 b9 b13+leadF a b*f5 b1 b5 b9 b13)-
      (leadE a b*e5 a2 a6 a10+leadE a b*e5 a2 a6 a10)*part2 a b-leadE a b*leadE a b*T).natDegree ≤ 17 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [T,D,leadE,leadF,preF,part2,f5,e5,mul_add,add_mul,term_mul,coeff_add,coeff_sub,
      term_coeff,Nat.reduceAdd]
    by_cases h19 : i = 19
    · subst i; norm_num; ring
    by_cases h23 : i = 23
    · subst i; norm_num; ring
    by_cases h27 : i = 27
    · subst i; norm_num; ring
    simp only [ite_eq_right (by omega : i ≠ 3),ite_eq_right (by omega : i ≠ 7),
      ite_eq_right (by omega : i ≠ 11),ite_eq_right (by omega : i ≠ 15),
      ite_eq_right h19,ite_eq_right h23,
      ite_eq_right h27]
    ring
  have hu : (U-T).natDegree ≤ 0 := by
    have he : (leadE a b*leadE a b).natDegree = 18 := by
      rw [← pow_two,natDegree_pow,leadE_degree]
    have hd : (leadE a b*leadE a b*(U-T)).natDegree ≤ 18 := by
      rw [show leadE a b*leadE a b*(U-T) =
        (term 2 1*(leadF a b*f5 b1 b5 b9 b13+leadF a b*f5 b1 b5 b9 b13)-
          (leadE a b*e5 a2 a6 a10+leadE a b*e5 a2 a6 a10)*part2 a b-leadE a b*leadE a b*T)-
        (term 2 1*(leadF a b*f5 b1 b5 b9 b13+leadF a b*f5 b1 b5 b9 b13)-
          (leadE a b*e5 a2 a6 a10+leadE a b*e5 a2 a6 a10)*part2 a b-leadE a b*leadE a b*U)
        by ring]
      exact (natDegree_sub_le ..).trans (max_le (hh.trans (by decide)) h)
    by_cases hz : U-T = 0
    · simp [hz]
    rw [natDegree_mul (by intro h;rw [h,natDegree_zero] at he;contradiction) hz,he] at hd
    omega
  have hs := coeff_eq_zero_of_natDegree_lt (hu.trans_lt (by decide : 0 < 1))
  simpa [hc,T,D,term_coeff] using hs

end J2.TwoForty.First
