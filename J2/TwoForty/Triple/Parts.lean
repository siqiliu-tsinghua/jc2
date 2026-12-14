module

public import J2.TwoForty.Triple.Rows

/-! # Polynomial parts at the leading angle -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial

variable {K : Type*} [Field K] {P A U T : Polynomial K} {m : ℕ}
    {a b a0 a2 a4 a6 a8 a10 b1 b3 b5 b7 b9 b11 b13 : K}

def part1 (a : K) := term 4 (1:K)+term 0 a
def part2 (a b : K) := term 8 (1:K)+term 4 (2*a)+term 0 (a^2+2*b)

theorem part_unique (h : (P-A*U).natDegree ≤ m) (g : (P-A*T).natDegree ≤ m)
    (hd : m < A.natDegree) : U = T := by
  by_contra hn
  have hu : U-T ≠ 0 := sub_ne_zero.mpr hn
  have ha : A ≠ 0 := by rintro rfl; simp at hd
  have ht : (A*(U-T)).natDegree ≤ m := by
    rw [show A*(U-T) = P-A*T-(P-A*U) by ring]
    exact (natDegree_sub_le ..).trans (max_le g h)
  rw [natDegree_mul ha hu] at ht
  omega

theorem part_bound (h : (P-A*U).natDegree ≤ m) (hp : P.natDegree ≤ m)
    {k : ℕ} (hk : A.natDegree+k = m) (ha : A ≠ 0) : U.natDegree ≤ k := by
  by_cases hu : U = 0
  · simp [hu]
  have hh : (A*U).natDegree ≤ m := by
    rw [← sub_sub_cancel P (A*U)]
    exact (natDegree_sub_le ..).trans (max_le hp h)
  rw [natDegree_mul ha hu] at hh
  omega

theorem leadE_degree (a b : K) : (leadE a b).natDegree = 9 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_add_le ..).trans (max_le
      ((natDegree_add_le ..).trans (max_le (term_deg _ _) ((term_deg _ _).trans (by decide))))
      ((term_deg _ _).trans (by decide)))
  simp [leadE,term_coeff]

theorem leadF_degree (a b : K) : (leadF a b).natDegree = 12 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le
      ((natDegree_add_le ..).trans (max_le (term_deg _ _) ((term_deg _ _).trans (by decide))))
      ((term_deg _ _).trans (by decide)))) ((term_deg _ _).trans (by decide)))
  simp [leadF,preF,term_coeff]

theorem part1_degree (a : K) : (part1 a).natDegree ≤ 4 :=
  (natDegree_add_le ..).trans (max_le (term_deg _ _) ((term_deg _ _).trans (by decide)))

theorem part2_degree (a b : K) : (part2 a b).natDegree ≤ 8 :=
  (natDegree_add_le ..).trans (max_le
    ((natDegree_add_le ..).trans (max_le (term_deg _ _) ((term_deg _ _).trans (by decide))))
    ((term_deg _ _).trans (by decide)))

theorem x_term : (X : Polynomial K) = term 1 (1:K) := by simp [term]

theorem xx_term : (X : Polynomial K)^2 = term 2 (1:K) := by simp [term]

theorem first_part (h : (X*leadF a b-leadE a b*U).natDegree ≤ 7) :
    U = part1 a := by
  rw [x_term] at h
  apply part_unique (m := 8) (h.trans (by decide)) _ (by rw [leadE_degree];decide)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp only [leadE,leadF,preF,part1,mul_add,add_mul,term_mul,
    coeff_add,coeff_sub,term_coeff,Nat.reduceAdd]
  by_cases h9 : i = 9
  · subst i; norm_num; ring
  by_cases h13 : i = 13
  · subst i; norm_num
  simp only [ite_eq_right (by omega : i ≠ 1),ite_eq_right (by omega : i ≠ 5),ite_eq_right h9,ite_eq_right h13]
  ring

theorem second_part [CharZero K]
    (h : (X^2*(leadF a b)^2-(leadE a b)^2*U).natDegree ≤ 17) :
    U = part2 a b := by
  rw [xx_term,pow_two,pow_two] at h
  apply part_unique h _ (by rw [← pow_two,natDegree_pow,leadE_degree];decide)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp only [leadE,leadF,preF,part2,mul_add,add_mul,term_mul,
    coeff_add,coeff_sub,term_coeff,Nat.reduceAdd]
  by_cases h18 : i = 18
  · subst i; norm_num; ring
  by_cases h22 : i = 22
  · subst i; norm_num; ring
  by_cases h26 : i = 26
  · subst i; norm_num
  simp only [ite_eq_right (by omega : i ≠ 2),ite_eq_right (by omega : i ≠ 6),
    ite_eq_right (by omega : i ≠ 10),ite_eq_right (by omega : i ≠ 14),ite_eq_right h18,ite_eq_right h22,ite_eq_right h26]
  ring

end J2.TwoForty.First
