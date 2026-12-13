module

public import J2.GD.Jet.Theta

/-! # The shifted Euler equation and its one exceptional coefficient -/

@[expose] public section
noncomputable section
namespace J2.GD
open Polynomial

variable {K : Type*} [Field K] {m n h q : ℕ} {f g : Polynomial K}

/-- Euler equation for the product of a root jet and Xʰ. -/
def shifted (m n h : ℕ) (f g : Polynomial K) :=
  theta m n f g + (↑(n*h:ℕ):Polynomial K)*(f*g)

theorem shifted_coeff (m n h : ℕ) (f g : Polynomial K) (i : ℕ) :
    (shifted m n h f g).coeff i =
      ∑ j ∈ Finset.range (i+1),
        ((m:K)*j+n*((h:K)-↑(i-j:ℕ)))*f.coeff j*g.coeff (i-j) := by
  rw [shifted,coeff_add,theta_sum,coeff_natCast_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => f.coeff j*g.coeff k),
    Finset.mul_sum,← Finset.sum_add_distrib,Nat.cast_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem shifted_factor (m n h : ℕ) (f g : Polynomial K) :
    shifted m n h f (X^h*g) = X^h*theta m n f g := by
  rw [shifted,theta_eq,theta_eq,derivative_mul,Nat.cast_mul]
  have he := scaled_derivative_pow (X : Polynomial K) h
  rw [derivative_X,mul_one] at he
  linear_combination -(n:Polynomial K)*f*g*he

theorem shifted_sub (m n h : ℕ) (f g p : Polynomial K) :
    shifted m n h f (g-p) = shifted m n h f g-shifted m n h f p := by
  rw [shifted,shifted,shifted,theta_sub]
  ring

theorem shifted_scale (m n h : ℕ) (f g : Polynomial K) (c : K) :
    shifted m n h f (C c*g) = C c*shifted m n h f g := by
  rw [shifted,shifted,theta_scale]
  ring

variable [CharZero K]

theorem shifted_unique (hn : 0 < n) (hf : f.coeff 0 ≠ 0)
    (he : X^q ∣ shifted m n h f g) (hh : h < q → g.coeff h = 0) :
    X^q ∣ g := by
  apply X_pow_dvd_iff.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hz : i = h
    · subst i; exact hh hi
    have ht := X_pow_dvd_iff.mp he i hi
    rw [shifted_coeff,Finset.sum_eq_single_of_mem 0 (by simp)] at ht
    · rw [Nat.cast_zero,mul_zero,zero_add,Nat.sub_zero] at ht
      exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (mul_ne_zero
        (Nat.cast_ne_zero.mpr hn.ne') (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hz))) hf)
    intro j hj' hj
    have := Finset.mem_range.mp hj'
    rw [ih _ (by omega) (by omega),mul_zero]

theorem shifted_start (hn : 0 < n) (hf : f.coeff 0 ≠ 0)
    (he : X^q ∣ shifted m n h f g) (hh : h ≤ q) : X^h ∣ g :=
  shifted_unique hn hf (dvd_trans (pow_dvd_pow X hh) he) (fun hl => (lt_irrefl _ hl).elim)

/-- For an integral exponent, subtract the exact solution of the homogeneous
equation. If the degree does not exceed the precision, only the final
coefficient can then remain. -/
theorem shifted_integral (hn : 0 < n) (hf : f.coeff 0 ≠ 0)
    (he : X^q ∣ shifted (m*n) n h f g) (hs : h+m*f.natDegree ≤ q)
    (hg : g.natDegree ≤ q) :
    ∃ a b : K, g = C a*X^q+C b*(X^h*f^m) := by
  let b := g.coeff h / f.coeff 0^m
  let V := C b*(X^h*f^m)
  have hh : shifted (m*n) n h f V = 0 := by
    rw [show V = C b*(X^h*f^m) from rfl,shifted_scale,shifted_factor,theta_eq,Nat.cast_mul]
    linear_combination -C b*X^h*X*(n:Polynomial K)*scaled_derivative_pow f m
  have hv : X^q ∣ g-V := by
    apply shifted_unique hn hf (m := m*n) (h := h)
    · rwa [shifted_sub,hh,sub_zero]
    intro _
    rw [coeff_sub,show V = C b*(X^h*f^m) from rfl,coeff_C_mul,coeff_X_pow_mul',
      ite_eq_left (by omega),Nat.sub_self,coeff_zero_eq_eval_zero,eval_pow,
      ← coeff_zero_eq_eval_zero,div_mul_cancel₀ _ (pow_ne_zero _ hf),sub_self]
  have hd : (g-V).natDegree ≤ q := by
    apply (natDegree_sub_le ..).trans
    refine max_le hg ((natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_))
    rwa [natDegree_X_pow,natDegree_pow]
  refine ⟨(g-V).coeff q,b,sub_eq_iff_eq_add.mp ?_⟩
  ext i
  rw [coeff_C_mul,coeff_X_pow]
  split
  · subst i; rw [mul_one]
  next hi =>
    rw [mul_zero]
    exact (lt_or_gt_of_ne hi).elim (X_pow_dvd_iff.mp hv i)
      (fun ht => coeff_eq_zero_of_natDegree_lt (hd.trans_lt ht))

end J2.GD
