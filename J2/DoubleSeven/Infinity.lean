module

public import J2.TwoTwentyEight.PairFactor

/-! # A polynomial formula for the coefficient at infinity -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {p q f g : K[X]} {i j m n d k l : ℕ} {a : K}
open TwoTwentyEight

/-- The coefficient of y⁻¹ of p / (y(y-1))^k, written as a
linear functional on polynomials without introducing a series field. -/
def rho (k : ℕ) : K[X] →ₗ[K] K :=
  (lcoeff K (2*k-1)).comp (modByMonicHom (span K^k))

theorem rho_dvd (h : span K^k ∣ p) : rho k p = 0 := by
  change (p %ₘ span K^k).coeff _ = 0
  rw [(modByMonic_eq_zero_iff_dvd (span_monic.pow _)).mpr h,coeff_zero]

theorem rho_congr (h : span K^k ∣ p-q) : rho k p = rho k q :=
  sub_eq_zero.mp ((map_sub (rho k) p q).symm.trans (rho_dvd h))

theorem rho_C (k : ℕ) (a : K) (p : K[X]) : rho k (C a*p) = a*rho k p := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

theorem rho_low (h : p.natDegree < 2*k) : rho k p = p.coeff (2*k-1) := by
  change (p %ₘ span K^k).coeff _ = _
  rw [(modByMonic_eq_self_iff (span_monic.pow k)).mpr ?_]
  apply degree_lt_degree
  simpa [natDegree_pow,span_degree,mul_comm] using h

theorem rho_zero (p : K[X]) : rho 0 p = 0 := rho_dvd (by simp)

theorem rho_shift (p : K[X]) (i j : ℕ) :
    rho (i+j) (span K^i*p) = rho j p := by
  by_cases hj : j = 0
  · subst j
    rw [rho_zero,add_zero]
    exact rho_dvd (dvd_mul_right _ _)
  let q := p %ₘ span K^j
  have hd : q.natDegree < 2*j := by
    have hh : span K^j ≠ 1 := by
      intro hh
      have he := congrArg natDegree hh
      rw [natDegree_pow,span_degree,natDegree_one] at he
      omega
    have ht := natDegree_modByMonic_lt p (span_monic.pow _) hh
    rw [natDegree_pow,span_degree] at ht
    unfold q
    omega
  have hq : span K^j ∣ p-q := dvd_sub_comm.mp (dvd_modByMonic_sub _ _)
  have hi : (span K^i).natDegree = 2*i := by rw [natDegree_pow,span_degree,mul_comm]
  have he : (span K^i).coeff (2*i) = 1 := hi ▸ (span_monic.pow i).coeff_natDegree
  have hu : (span K^i*q).natDegree < 2*(i+j) := by
    have := natDegree_mul_le (p := span K^i) (q := q)
    omega
  rw [rho_congr (q := span K^i*q) (by rw [pow_add,← mul_sub]; exact mul_dvd_mul_left _ hq),
    rho_congr hq,rho_low hu,rho_low hd,show 2*(i+j)-1 = 2*i+(2*j-1) by omega,
    coeff_mul_add_eq_of_natDegree_le hi.le (show q.natDegree ≤ 2*j-1 by omega),he,one_mul]

theorem rho_bound (hd : p.natDegree < 2*k) (h : ∀ i < j, rho k (X^i*p) = 0) :
    p.natDegree + j < 2*k ∨ p = 0 := by
  by_cases hp : p = 0
  · exact .inr hp
  left
  by_contra! hh
  let i := 2*k-1-p.natDegree
  have he : i+p.natDegree = 2*k-1 := by unfold i; omega
  have hv := h i (by unfold i; omega)
  rw [rho_low (by exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow]; omega)),
    ← he,Nat.add_comm i,coeff_X_pow_mul,coeff_natDegree] at hv
  exact (leadingCoeff_ne_zero.mpr hp) hv

def mass (k n : ℕ) : ℕ :=
  if 0 < k ∧ k ≤ n then (n-k).choose (k-1) else 0

private theorem mass_step (k n : ℕ) :
    mass (k+1) (n+2) = mass (k+1) (n+1)+mass k n := by
  cases k with
  | zero => simp [mass]
  | succ k =>
    by_cases h : k+1 ≤ n
    · simp only [mass,ite_eq_left (show 0 < k+1+1 ∧ k+1+1 ≤ n+2 by omega),
        ite_eq_left (show 0 < k+1+1 ∧ k+1+1 ≤ n+1 by omega),
        ite_eq_left (show 0 < k+1 ∧ k+1 ≤ n by omega)]
      rw [show n+2-(k+1+1) = n-(k+1)+1 by omega,show n+1-(k+1+1) = n-(k+1) by omega]
      simp only [Nat.add_sub_cancel,Nat.choose_succ_succ]
      exact add_comm _ _
    · simp only [mass]
      split_ifs <;> try omega
      rw [show n+2-(k+1+1) = 0 by omega]
      simp

theorem rho_power (k n : ℕ) : rho k (X^n : K[X]) = (mass k n : K) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases k with
    | zero => simp [rho_zero,mass]
    | succ k =>
      match n with
      | 0 =>
        rw [rho_low (by rw [natDegree_X_pow]; omega),coeff_X_pow]
        simp [mass,show 2*(k+1)-1 ≠ 0 by omega]
      | 1 =>
        rw [rho_low (by rw [natDegree_X_pow]; omega),coeff_X_pow]
        cases k <;> simp [mass]
      | n+2 =>
        rw [show (X:K[X])^(n+2) = X^(n+1)+span K*X^n by
          rw [span,pow_add,pow_succ]; ring,map_add]
        have ht : rho (k+1) (span K*X^n) = rho k (X^n) := by
          simpa [add_comm] using rho_shift (X^n : K[X]) 1 k
        rw [ht,ih _ (by omega),ih _ (by omega),mass_step,Nat.cast_add]

end J2.DoubleSeven
