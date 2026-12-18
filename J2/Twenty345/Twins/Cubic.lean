module

public import J2.Twenty345.Twins.Center

/-! # The four clock coefficients in a two-triple fibre -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι R : Type*} [CommRing R] [Nontrivial R] {s : Finset ι} {x : ι → R}
    {m : ι → ℕ} {a b c l v : R}

theorem cubic (hc : s.card = 5) (hu : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i-x j))
    (he : ∀ i ∈ s, a*x i^3+b*x i^2+c*x i+l = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ l = 0 := by
  let W := C a*X^3+C b*X^2+C c*X^1+C l
  have hd : sites s x ∣ W := by
    apply sites_dvd hu
    intro i hi
    simp only [W,eval_add,eval_mul,eval_C,eval_X,eval_pow,pow_one]
    exact he i hi
  have hz : W = 0 := by
    by_contra hn
    have hh := (sites_monic s x).natDegree_le_of_dvd hn hd
    have hl := (natDegree_add_le ..).trans (max_le_max
      ((natDegree_add_le ..).trans (max_le_max
        ((natDegree_add_le ..).trans (max_le_max
          (natDegree_C_mul_X_pow_le a 3) (natDegree_C_mul_X_pow_le b 2)))
        (natDegree_C_mul_X_pow_le c 1))) (natDegree_C (R := R) l).le)
    rw [sites_degree,hc] at hh
    exact absurd (hh.trans hl) (by decide)
  have h (j : ℕ) := congrArg (fun f : Polynomial R => f.coeff j) hz
  simp only [W,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at h
  exact ⟨by simpa using h 3,by simpa using h 2,by simpa using h 1,by simpa using h 0⟩

omit [Nontrivial R] in
theorem linear_part (hs : num s m 2 = 1) (x : ι → R) :
    ∃ b, part s x m 2 = X+C b := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hs
  exact ⟨-x i,by rw [part,hi,sites,Finset.prod_singleton,map_neg,sub_eq_add_neg]⟩

omit [Nontrivial R] in
theorem quadratic_part (hs : num s m 1 = 2) (x : ι → R) :
    ∃ l c, part s x m 1 = X^2+C l*X+C c := by
  obtain ⟨i,j,hn,hj⟩ := Finset.card_eq_two.mp hs
  refine ⟨-(x i+x j),x i*x j,?_⟩
  rw [part,hj,sites,Finset.prod_insert (by simpa using hn),Finset.prod_singleton,
    map_neg,map_add,map_mul]
  ring

omit [Nontrivial R] in
theorem weight_at (hs : ∀ k ∈ s, m k ≤ 3) {i : ι} (hi : i ∈ s) :
    (sign m i : R)*gap s x i = (bracket (part s x m 3) (part s x m 2)
      (part s x m 1) (part s x m 0)).eval (x i) := by
  rw [← (factored x hs).2,numerator,eval_finsetSum]
  rw [Finset.sum_eq_single_of_mem i hi,eval_mul,eval_C,sites_gap]
  intro j hj hj'
  rw [eval_mul,sites_eval x (Finset.mem_erase.mpr ⟨hj'.symm,hi⟩),mul_zero]

omit [Nontrivial R] in
theorem expand_clock [CharP R 5] (x b l c : R) :
    (bracket (X^2-1) (X+C b) (X^2+C l*X+C c) 1).eval x =
    (2*b+l)*x^3+(-1-2*b*l+2*c)*x^2+(2*b-2*l-b*c)*x+(b*l+2*c) := by
  norm_num [bracket,derivative_mul,derivative_pow,eval_add,eval_sub,eval_mul,eval_pow,map_ofNat]
  grind only

end J2.Twenty345.Twins
