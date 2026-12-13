module

public import J2.Univariate.Orders

/-! # Diagonal Euler operators on one-variable polynomials -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2

variable {K : Type*} [Field K] {f g : Polynomial K} {a b : ℤ} {n i : ℕ}

def eulerOp (a b : ℤ) (f : Polynomial K) : Polynomial K :=
  (a:Polynomial K)*f-(b:Polynomial K)*(X*derivative f)

theorem coeff_eulerOp (a b : ℤ) (f : Polynomial K) (i : ℕ) :
    (eulerOp a b f).coeff i = ((a-b*i:ℤ):K)*f.coeff i := by
  rw [eulerOp,coeff_sub,coeff_intCast_mul,coeff_intCast_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul,coeff_derivative]
    push_cast; ring

theorem polynomial_single (h : ∀ i, i ≠ n → f.coeff i = 0) :
    f = C (f.coeff n) * X^n := by
  ext i
  rw [coeff_C_mul_X_pow]
  split <;> rename_i hi
  · rw [hi]
  · exact h _ hi

theorem polynomial_single_of_bounds (h₁ : n ≤ f.natTrailingDegree) (h₂ : f.natDegree ≤ n) :
    f = C (f.coeff n) * X^n := by
  apply polynomial_single
  intro i hi
  rcases lt_or_gt_of_ne hi with h|h
  · exact coeff_eq_zero_of_lt_natTrailingDegree (h.trans_le h₁)
  · exact coeff_eq_zero_of_natDegree_lt (h₂.trans_lt h)

variable [CharZero K]

theorem euler_coeff_eq_zero (h : eulerOp a b f = g) (hg : g.coeff i = 0)
    (hi : a ≠ b*i) : f.coeff i = 0 := by
  rw [← h,coeff_eulerOp] at hg
  exact (mul_eq_zero.mp hg).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hi))

theorem euler_kernel (h : eulerOp a b f = 0) (hn : f ≠ 0) :
    a = b*f.natDegree := by
  by_contra he
  exact leadingCoeff_ne_zero.mpr hn (euler_coeff_eq_zero h (coeff_zero _) he)

theorem euler_single (h : eulerOp a b f = 0) (hb : b ≠ 0) (he : a = b*n) :
    f = C (f.coeff n)*X^n := by
  apply polynomial_single
  intro i hi
  exact euler_coeff_eq_zero h (coeff_zero _) (fun hv =>
    hi (Nat.cast_injective (R := ℤ) (mul_left_cancel₀ hb (hv.symm.trans he))))

theorem euler_zero (h : eulerOp a b f = 0) (hn : ¬ b ∣ a) : f = 0 :=
  by_contra fun he => hn ⟨_,euler_kernel h he⟩

theorem euler_source {c : K} (h : eulerOp a b f = C c*X^n) (hi : i ≠ n) (he : a ≠ b*i) :
    f.coeff i = 0 :=
  euler_coeff_eq_zero h (by rw [coeff_C_mul_X_pow,ite_eq_right hi]) he

theorem euler_degree (h : eulerOp a b f = g) (hg : g.natDegree ≤ n)
    (he : ∀ i : ℕ, n < i → a ≠ b*i) : f.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  exact euler_coeff_eq_zero h (coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)) (he _ hi)

theorem euler_trailing (h : eulerOp a b f = g) (hf : f ≠ 0) (hg : n ≤ g.natTrailingDegree)
    (he : ∀ i : ℕ, i < n → a ≠ b*i) : n ≤ f.natTrailingDegree := by
  by_contra! hl
  exact coeff_natTrailingDegree_ne_zero.mpr hf
    (euler_coeff_eq_zero h (coeff_eq_zero_of_lt_natTrailingDegree (hl.trans_le hg)) (he _ hl))

end J2
