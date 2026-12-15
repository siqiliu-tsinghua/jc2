module

public import J2.OuterFour.Primitives

/-! # Rotation orbits and high-degree cutoffs for the first two rows -/

@[expose] public section
noncomputable section
namespace J2.OuterFour
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R T U V W : Plane K} {J a b w z c d : K}
    {p q e g N A B F L : K[X]} {m n k i j : ℕ}

open GD Approx Opposite SevenPairs

omit [CharZero K] [IsAlgClosed K] in
theorem support (s : Stage P Q a g) (hi : (coeffX (lower P) i).coeff j ≠ 0) :
    ∃ n : ℕ, 42+i = 2*n+j := by
  rw [coeffX_coeff,lower,focus] at hi
  obtain ⟨d,hd,he⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hi)
  have hw := s.tie.first d hd
  rw [idx_eq_iff,wt_inward] at he
  rw [wt_inward] at hw
  refine ⟨d 0,?_⟩
  norm_num at hw he
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem degree (s : Stage P Q a g) (i : ℕ) :
    (coeffX (lower P) i).natDegree ≤ 42+i := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_contra hn
  obtain ⟨n,h⟩ := support s hn
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem reflection (s : Stage P Q a g) (i : ℕ) :
    (coeffX (lower P) i).comp (-X) = C ((-1:K)^i)*coeffX (lower P) i := by
  ext j
  have hh := Good.coeff_dilate (-1) (coeffX (lower P) i) j
  change ((coeffX (lower P) i).comp (C (-1)*X)).coeff j = _ at hh
  rw [map_neg,map_one,neg_one_mul] at hh
  rw [hh,coeff_C_mul,mul_comm]
  by_cases he : (coeffX (lower P) i).coeff j = 0
  · rw [he,mul_zero,mul_zero]
  obtain ⟨n,hn⟩ := support s he
  have ht := congrArg ((-1:K)^·) hn
  simp only [pow_add,pow_mul,neg_one_sq,one_pow,one_mul,show (-1:K)^42 = 1 by
    rw [show 42 = 2*21 by decide,pow_mul,neg_one_sq,one_pow]] at ht
  rw [ht]

omit [CharZero K] [IsAlgClosed K] in
theorem expand_even (f : K[X]) : (expand K 2 f).comp (-X) = expand K 2 f := by
  rw [expand_eq_comp_X_pow,comp_assoc,pow_comp,X_comp,neg_sq]

omit [IsAlgClosed K] in
theorem even_part (hf : F.comp (-X) = F) : ∃ f, F = expand K 2 f := by
  refine ⟨_,expand_contract_of_support (by decide) ?_⟩
  intro i hi
  by_contra hn
  have h := Good.coeff_dilate (-1) F i
  change (F.comp (C (-1)*X)).coeff i = _ at h
  have hv : (-1:K)^i = -1 := by
    obtain ⟨r,hr⟩ : Odd i := by rw [Nat.odd_iff]; omega
    rw [hr,pow_add,pow_mul,neg_one_sq,one_pow,one_mul,pow_one]
  rw [map_neg,map_one,neg_one_mul,hf,hv] at h
  apply hi
  linear_combination h/2

omit [IsAlgClosed K] in
theorem odd_part (hf : F.comp (-X) = -F) : ∃ f, F = X*expand K 2 f := by
  have hh := congrArg (fun p : K[X] => p.eval 0) hf
  simp only [eval_comp,eval_neg,eval_X,neg_zero] at hh
  obtain ⟨U,hU⟩ := X_dvd_iff.mpr (show F.coeff 0 = 0 by
    rw [coeff_zero_eq_eval_zero]; linear_combination hh/2)
  rw [hU,mul_comp,X_comp,neg_mul,neg_inj] at hf
  obtain ⟨f,rfl⟩ := even_part (mul_left_cancel₀ X_ne_zero hf)
  exact ⟨_,hU⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Split.face (h : Split g L j) (a : K) :
    stem a g = expand K 2 (C (a^2)*X^(j/2)*L) := by
  have hj : 2*(j/2) = j := by have := h.shape; omega
  rw [stem,h.split,map_mul,map_mul,expand_C,map_pow (expand K 2),expand_X,← pow_mul,hj,mul_assoc]

omit [IsAlgClosed K] in
theorem odd_bound (hf : F.comp (-X) = -F) (hd : F.natDegree ≤ 2*n+1) :
    ∃ f, F = X*expand K 2 f ∧ f.natDegree ≤ n := by
  obtain ⟨f,rfl⟩ := odd_part hf
  refine ⟨f,rfl,?_⟩
  by_cases hh : f = 0
  · simp [hh]
  rw [natDegree_mul X_ne_zero ((expand_ne_zero (by decide)).mpr hh),natDegree_X,
    natDegree_expand] at hd
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem deriv_even (f : K[X]) :
    derivative (expand K 2 f) = 2*X*expand K 2 (derivative f) := by
  rw [derivative_expand]; norm_num; ring

omit [CharZero K] [IsAlgClosed K] in
theorem deriv_neg (p : K[X]) :
    (derivative p).comp (-X) = -derivative (p.comp (-X)) := by
  rw [derivative_comp,map_neg,derivative_X,neg_one_mul,neg_neg]

end J2.OuterFour
