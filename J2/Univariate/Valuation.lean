module

public import J2.Univariate.Euler

/-! # Divisibility by powers of X, allowing a zero polynomial -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {f g : Polynomial K} {n m : ℕ} {a b : ℤ}

theorem xt_of_dvd (hf : f ≠ 0) (h : X^n ∣ f) : n ≤ f.natTrailingDegree := by
  by_contra! ht
  exact coeff_natTrailingDegree_ne_zero.mpr hf (X_pow_dvd_iff.mp h _ ht)

theorem dvd_of_xt (h : n ≤ f.natTrailingDegree) : X^n ∣ f :=
  X_pow_dvd_iff.mpr fun _ hl => coeff_eq_zero_of_lt_natTrailingDegree (hl.trans_le h)

theorem xt_mul (hf : f ≠ 0) (hg : g ≠ 0) (h : X^n ∣ f*g) :
    n ≤ f.natTrailingDegree+g.natTrailingDegree := by
  rw [← natTrailingDegree_mul hf hg]
  exact xt_of_dvd (mul_ne_zero hf hg) h

theorem xt_zero (h : f.eval 0 ≠ 0) : f.natTrailingDegree = 0 :=
  natTrailingDegree_eq_zero.mpr (Or.inr (by rwa [coeff_zero_eq_eval_zero]))

theorem xt_cancel (hf : f ≠ 0) (h : X^n ∣ f*g) (hn : f.natDegree < n) : g.eval 0 = 0 := by
  by_contra hg
  have ht := xt_mul hf (show g ≠ 0 from fun e => hg (by rw [e,eval_zero])) h
  rw [xt_zero hg,add_zero] at ht
  exact hn.not_ge (ht.trans (natTrailingDegree_le_natDegree _))

theorem xpow_mul {u v : ℕ} (h : X^u ∣ f) (k : X^v ∣ g) (he : n ≤ u+v) :
    X^n ∣ f*g :=
  (pow_dvd_pow X he).trans (by rw [pow_add]; exact mul_dvd_mul h k)

theorem xpow_pow {u v : ℕ} (h : X^u ∣ f) (he : n ≤ u*v) : X^n ∣ f^v :=
  (pow_dvd_pow X he).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h v)

theorem euler_dvd [CharZero K] (h : eulerOp a b f = g) (hg : X^n ∣ g)
    (hn : ∀ i : ℕ, i < n → a ≠ b*i) : X^n ∣ f :=
  X_pow_dvd_iff.mpr fun i hi => euler_coeff_eq_zero h (X_pow_dvd_iff.mp hg i hi) (hn i hi)

theorem euler_scaled [CharZero K] {c : K} (hc : c ≠ 0)
    (h : C c*eulerOp a b f = g) : eulerOp a b f = C c⁻¹*g := by
  rw [← h,← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]

theorem nz_of_euler_ne {a b : ℤ} (h : eulerOp a b f = g) (hg : g ≠ 0) : f ≠ 0 :=
  fun he => hg (by rw [← h,he]; simp [eulerOp])

end J2
