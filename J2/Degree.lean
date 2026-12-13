module

public import J2.Calculus
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! # Degree and kernel of formal partial differentiation -/

@[expose] public section
noncomputable section
open MvPolynomial

namespace J2

abbrev Exponent := Fin 2 →₀ ℕ

section
variable {K : Type*} [CommRing K] {P : Plane K} {i : Fin 2} {m : Exponent}

theorem degree_mem (hm : m ∈ P.support) :
    Finsupp.degree m ≤ P.totalDegree := le_totalDegree hm

theorem degree_pair (m : Exponent) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem degree_bound {d : ℕ} (h : ∀ m ∈ P.support, Finsupp.degree m ≤ d) :
    P.totalDegree ≤ d := Finset.sup_le h

theorem monomial_pair (m : Exponent) (a : K) :
    monomial m a = C a * (x K ^ m 0 * y K ^ m 1) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]

theorem mem_of_pderiv (hm : m ∈ (pderiv i P).support) :
    m + Finsupp.single i 1 ∈ P.support := by
  rw [mem_support_iff, coeff_pderiv] at hm
  exact mem_support_iff.mpr (left_ne_zero_of_mul hm)

theorem degree_pderiv_le (P : Plane K) (i : Fin 2) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  apply degree_bound
  intro m hm
  have h := degree_mem (mem_of_pderiv hm)
  rw [map_add, Finsupp.degree_single] at h
  omega

theorem degree_pderiv_lt (h : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have hp : P.totalDegree ≠ 0 := by
    intro hz
    rw [totalDegree_eq_zero_iff_eq_C.mp hz, pderiv_C] at h
    contradiction
  have := degree_pderiv_le P i
  omega

theorem pderiv_eq_zero_of_dvd [NoZeroDivisors K] (h : P ∣ pderiv i P) :
    pderiv i P = 0 := by
  by_contra hn
  exact (degree_pderiv_lt hn).not_ge (totalDegree_le_of_dvd_of_isDomain h hn)

end

section

variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
variable {P : Plane K} {i : Fin 2} {m : Exponent}

theorem exp_zero_of_pderiv_zero (h : pderiv i P = 0) (hm : m ∈ P.support) :
    m i = 0 := by
  by_contra hn
  have hle : Finsupp.single i 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hn)
  have hc := coeff_pderiv (i := i) P (m - Finsupp.single i 1)
  rw [h, tsub_add_cancel_of_le hle] at hc
  let v : Exponent := m - Finsupp.single i 1
  have nz : (v i : K) + 1 ≠ 0 := by
    rw [← Nat.cast_add_one]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact mul_ne_zero (mem_support_iff.mp hm) nz hc.symm

theorem eq_C_of_pderiv_zero (h₀ : pderiv 0 P = 0) (h₁ : pderiv 1 P = 0) :
    P = C (P.coeff 0) := by
  apply totalDegree_eq_zero_iff_eq_C.mp
  apply Nat.eq_zero_of_le_zero
  apply degree_bound
  intro m hm
  rw [degree_pair, exp_zero_of_pderiv_zero h₀ hm, exp_zero_of_pderiv_zero h₁ hm]

/-- If the Y derivative vanishes, substitution into Y has no effect. -/
theorem subst_of_pderiv_one_zero (h : pderiv 1 P = 0) (Q : Plane K) :
    subst (x K) Q P = P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [monomial_pair, exp_zero_of_pderiv_zero h hm]
  simp

theorem subst_of_pderiv_zero_zero (h : pderiv 0 P = 0) (Q : Plane K) :
    subst Q (y K) P = P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [monomial_pair, exp_zero_of_pderiv_zero h hm]
  simp

end

end J2
