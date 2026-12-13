module

public import J2.Residue.Basic

/-! # Horizontal coefficients and exact finite truncations -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {i j m n : ℕ} {d : ℤ}

def coeffX (P : Plane K) (i : ℕ) : Polynomial K := slice (subst (y K) (x K) P) i

theorem coeffX_coeff (P : Plane K) (i j : ℕ) : (coeffX P i).coeff j = entry P i j := by
  rw [coeffX,slice_coeff,entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [P.as_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    mul_comm (y K ^ _),← show monomial (idx (t 1) (t 0)) (P.coeff t) =
      C (P.coeff t)*(x K^t 1*y K^t 0) by rw [monomial_pair,idx_left,idx_right],
    ← monomial_pair,coeff_monomial,coeff_monomial]
  simp only [idx_eq_iff,show t = idx i j ↔ t 1 = j ∧ t 0 = i by
    constructor
    · rintro rfl; simp
    · intro h; exact exp_ext (by simp [h.2]) (by simp [h.1])]

@[simp] theorem coeffX_zero (P : Plane K) : coeffX P 0 = border P := by
  ext j
  rw [coeffX_coeff,border_coeff,entry]

theorem coeffX_mul (P Q : Plane K) (i : ℕ) :
    coeffX (P*Q) i = ∑ l ∈ Finset.range (i+1), coeffX P l * coeffX Q (i-l) := by
  simp only [coeffX,map_mul,slice_mul]

theorem coeffX_add (P Q : Plane K) (i : ℕ) :
    coeffX (P+Q) i = coeffX P i+coeffX Q i := by simp only [coeffX,map_add,slice_add]

theorem coeffX_sub (P Q : Plane K) (i : ℕ) :
    coeffX (P-Q) i = coeffX P i-coeffX Q i := by simp only [coeffX,map_sub,slice_sub]

theorem coeffX_nat (n : ℕ) (P : Plane K) (i : ℕ) :
    coeffX ((n:Plane K)*P) i = n*coeffX P i := by simp only [coeffX,map_mul,map_natCast,slice_nat]

theorem coeffX_pad (P : Plane K) (m n : ℕ) : coeffX (x K^m*P) (m+n) = coeffX P n := by
  ext j
  rw [coeffX_coeff,coeffX_coeff,← slice_coeff,← slice_coeff,slice_x_pow_mul,add_comm m,
    Polynomial.coeff_X_pow_mul]

theorem coeffX_vanish (h : x K^m ∣ P) (hi : i < m) : coeffX P i = 0 := by
  ext j
  rw [coeffX_coeff,Polynomial.coeff_zero,x_dvd_entry h hi]

theorem coeffX_eq (h : x K^m ∣ P-Q) (hi : i < m) : coeffX P i = coeffX Q i := by
  have ht := coeffX_vanish h hi
  rwa [coeffX_sub,sub_eq_zero] at ht

theorem Bound.coeffX_zero (h : Bound (axis 0) P d) (hi : d < i) : coeffX P i = 0 := by
  ext j
  rw [coeffX_coeff,Polynomial.coeff_zero]
  by_contra hn
  have := h _ (mem_support_iff.mpr hn)
  rw [wt_axis,idx_left] at this
  omega

theorem bound_of_coeffX (h : ∀ i : ℕ, d < i → coeffX P i = 0) : Bound (axis 0) P d := by
  intro t ht
  rw [wt_axis]
  by_contra! hl
  have := coeffX_coeff P (t 0) (t 1)
  rw [h _ hl,Polynomial.coeff_zero,entry,idx_eta] at this
  exact mem_support_iff.mp ht this.symm

theorem Bound.unpad_x (h : Bound (axis 0) (x K^m*P) d) : Bound (axis 0) P (d-m) := by
  apply bound_of_coeffX
  intro i hi
  rw [← coeffX_pad P m i,h.coeffX_zero (by omega)]

theorem Bound.equal_of_dvd (hp : Bound (axis 0) P d) (hq : Bound (axis 0) Q d)
    (hi : d < i) (h : x K^i ∣ P-Q) : P = Q := by
  ext t
  rw [← idx_eta t,← entry,← entry,← coeffX_coeff,← coeffX_coeff]
  by_cases ht : t 0 < i
  · rw [coeffX_eq h ht]
  rw [hp.coeffX_zero (by omega),hq.coeffX_zero (by omega)]

theorem cut_x (P : Plane K) (m : ℕ) :
    ∃ A B, P = A + x K^m*B ∧ Bound (axis 0) A ((m:ℤ)-1) := by
  classical
  let f := fun t => monomial t (P.coeff t)
  let s := P.support.filter fun t => t 0 < m
  have he : P = ∑ t ∈ s, f t + ∑ t ∈ P.support.filter (fun t => ¬t 0 < m), f t := by
    unfold s
    rw [Finset.sum_filter_add_sum_filter_not]
    exact P.as_sum
  have ht : x K^m ∣ ∑ t ∈ P.support.filter (fun t => ¬t 0 < m), f t := by
    apply Finset.dvd_sum
    intro t ht
    have hh := (Finset.mem_filter.mp ht).2
    unfold f
    rw [monomial_pair]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  obtain ⟨B,hb⟩ := ht
  rw [hb] at he
  refine ⟨_,B,he,bound_sum ?_⟩
  intro t ht
  apply (bound_of_homogeneous (isWeightedHomogeneous_monomial (axis 0) t _ rfl)).mono
  change wt (axis 0) t ≤ (m:ℤ)-1
  rw [wt_axis]
  have := (Finset.mem_filter.mp ht).2
  omega

end J2
