module

public import J2.Residue.Amplitude
public import Mathlib.Algebra.Polynomial.Reverse

/-! # Reading a residue from the two highest coefficients spaced five apart -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Triples
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V W G : Plane K} {f g F S : K[X]} {x₁ x₂ x₃ a b c d e p q r s u v w z J : K} {i j : ℕ}

omit [CharZero K] [IsAlgClosed K] in
private theorem mul_cut (f g : K[X]) (i : ℕ) :
    (f*g).coeff i = ∑ k ∈ Finset.range (i+1), f.coeff k*g.coeff (i-k) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => f.coeff j*g.coeff k)]

structure Gap (f : K[X]) (i : ℕ) (a b : K) : Prop where
  degree : f.natDegree ≤ i
  head : (reflect i f).coeff 0 = a
  tail : (reflect i f).coeff 5 = b
  gap : ∀ k : ℕ, 0 < k → k < 5 → (reflect i f).coeff k = 0

omit [CharZero K] [IsAlgClosed K] in
theorem Gap.mul (hf : Gap f i a b) (hg : Gap g j c d) :
    Gap (f*g) (i+j) (a*c) (a*d+b*c) := by
  have hf' := hf.gap
  have hg' := hg.gap
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hf.degree hg.degree),?_,?_,?_⟩
  · rw [reflect_mul _ _ hf.degree hg.degree]
    rw [mul_cut,Finset.sum_range_one,Nat.sub_zero,hf.head,hg.head]
  · rw [reflect_mul _ _ hf.degree hg.degree]
    simp only [mul_cut,Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub,Nat.sub_zero,hf.head,hg.head,hf.tail,hg.tail,hf' 1 (by decide) (by decide),hf' 2 (by decide) (by decide),hf' 3 (by decide) (by decide),hf' 4 (by decide) (by decide),zero_mul,add_zero,zero_add]
  intro k hk hl
  rw [reflect_mul _ _ hf.degree hg.degree,mul_cut]
  refine Finset.sum_eq_zero fun l h => ?_
  rw [Finset.mem_range] at h
  by_cases h₀ : l = 0
  · rw [hg' _ (by omega) (by omega),mul_zero]
  rw [hf' _ (by omega) (by omega),zero_mul]

omit [CharZero K] [IsAlgClosed K] in
theorem gapTerm (i : ℕ) (a : K) : Gap (C a*X^i) i a 0 := by
  refine ⟨(natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le,?_,?_,?_⟩
  · rw [coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,coeff_C_mul_X_pow,ite_eq_left rfl]
  · rw [coeff_reflect,coeff_C_mul_X_pow]
    rcases le_or_gt 5 i with h|h
    · rw [revAt_le h]; split <;> first | omega | rfl
    · rw [revAt_eq_self_of_lt h]; split <;> first | omega | rfl
  intro k hk _
  rw [coeff_reflect,coeff_C_mul_X_pow]
  rcases le_or_gt k i with h|h
  · rw [revAt_le h]; split <;> first | omega | rfl
  · rw [revAt_eq_self_of_lt h]; split <;> first | omega | rfl

omit [CharZero K] [IsAlgClosed K] in
theorem Gap.difference (hf : Gap f 64 a b) (hg : Gap g 64 a d) :
    (f-g).natDegree < 60 ∧ (f-g).coeff 59 = b-d := by
  have hd := natDegree_sub_le f g |>.trans (max_le hf.degree hg.degree)
  have hz (j : ℕ) (hl : j < 5) : (f-g).coeff (64-j) = 0 := by
    rw [coeff_sub,← revAt_le (by omega : j ≤ 64),← coeff_reflect,← coeff_reflect]
    rcases (Nat.zero_le j).eq_or_lt with he|he
    · rw [← he,hf.head,hg.head,sub_self]
    rw [hf.gap j he hl,hg.gap j he hl,sub_self]
  refine ⟨lt_of_le_of_lt (show (f-g).natDegree ≤ 59 from ?_) (by decide),?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    by_cases hh : 64 < j
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
    simpa only [show 64-(64-j) = j by omega] using hz (64-j) (by omega)
  have ht := hf.tail
  have hu := hg.tail
  rw [coeff_reflect,revAt_le (by decide)] at ht hu
  rw [coeff_sub,← ht,← hu]

omit [IsAlgClosed K] in
theorem gap_amplitude (hf : Gap f 15 (u^5) (u^5*a)) (hg : Gap g 21 (u^7) (u^7*p))
    (hd : f.natDegree = 15) (ha : -5*p+7*a = 0) :
    Amplitude (f^4) (X*g^3) (u*a/5) := by
  have hl := (gapTerm 1 (1:K)).mul ((hg.mul hg).mul hg)
  have hr := (gapTerm 4 u).mul ((hf.mul hf).mul (hf.mul hf))
  have he : (1:K)*(u^7*u^7*u^7) = u*(u^5*u^5*(u^5*u^5)) := by ring
  rw [he,show C (1:K)*X^1 = X by simp,show g*g*g = g^3 by ring] at hl
  rw [show f*f*(f*f) = f^4 by ring] at hr
  obtain ⟨h₀,h₁⟩ := hl.difference hr
  refine ⟨X*g^3-C u*X^4*f^4,by rw [natDegree_pow,hd]; exact h₀,?_,?_⟩
  · have hh := hf.head
    rw [coeff_reflect,revAt_zero] at hh
    rw [natDegree_pow,hd,leadingCoeff_pow,leadingCoeff,hd,hh,show 4*15-1 = 59 by rfl,h₁]
    linear_combination -3/5*u^21*ha
  · rw [sub_sub_cancel]
    exact dvd_mul_left _ _

end J2.ThreeEightyNine.Triples
