module

public import J2.DoubleRim.Conic

/-! # The quadratic-free case of the last source equation -/

@[expose] public section
noncomputable section
namespace J2.DoubleRim
open Polynomial

variable {K : Type*} [Field K] {P Q R S H T : Plane K}
    {a b c d e t l u v w z p q r J : K} {m n i j k : ℕ} {f g : K[X]}
open MvPolynomial (pderiv)
variable [CharZero K]

/-- A polynomial primitive would force the quadratic coefficient to
vanish. Differentiating twice detects it at any root of g. -/
theorem small [IsAlgClosed K] (hj : J ≠ 0) (hd : g.natDegree ≤ 2)
    (he : 2*f*derivative g-derivative f*g = C J) :
    derivative (derivative g) = 0 := by
  have hz : (derivative (derivative g)).natDegree = 0 := by
    have := natDegree_derivative_le g
    have := natDegree_derivative_le (derivative g)
    omega
  have h₁ : derivative f*derivative g+2*f*derivative (derivative g)-
      derivative (derivative f)*g = 0 := by
    have ht := congrArg derivative he
    rw [map_sub,derivative_mul,derivative_mul,derivative_mul,derivative_ofNat,derivative_C] at ht
    linear_combination ht
  have h₂ : 3*derivative f*derivative (derivative g)-
      derivative (derivative (derivative f))*g = 0 := by
    have ht := congrArg derivative h₁
    simp only [map_sub,map_add,derivative_mul,derivative_ofNat,derivative_eq_zero.mpr hz,
      map_zero] at ht
    linear_combination ht
  by_cases h : g.natDegree = 0
  · rw [derivative_eq_zero.mpr h,map_zero]
  obtain ⟨z,hs⟩ := IsAlgClosed.exists_root g (degree_ne_of_natDegree_ne h)
  have hu := congrArg (Polynomial.eval z) he
  have hv := congrArg (Polynomial.eval z) h₁
  have hw := congrArg (Polynomial.eval z) h₂
  simp only [IsRoot.def] at hs
  simp only [eval_sub,eval_mul,eval_add,eval_ofNat,hs,eval_zero,eval_C,mul_zero,sub_zero] at hu hv hw
  rw [eq_C_of_natDegree_eq_zero hz]
  rw [eq_C_of_natDegree_eq_zero hz,eval_C] at hv hw
  by_contra hn
  have hn' : (derivative (derivative g)).coeff 0 ≠ 0 := by simpa using hn
  have he' := (mul_eq_zero.mp ((mul_eq_zero.mp hw).resolve_right hn')).resolve_left (by norm_num)
  rw [he',zero_mul,zero_add] at hv
  have hv' := (mul_eq_zero.mp hv).resolve_right hn'
  exact hj (by linear_combination -hu + (derivative g).eval z*hv')

theorem opposite [IsAlgClosed K] (hj : J ≠ 0) (hd : g.natDegree ≤ 2)
    (he : 2*f*derivative g-derivative f*g = C J)
    (hb : b ≠ 0) (h₀ : f.eval 0 = 0) (h₁ : f.eval b = 0) :
    g.eval 0 + g.eval b = 0 := by
  have ht := small hj hd he
  have h₂ : derivative (derivative f)*g = derivative f*derivative g := by
    have hv := congrArg derivative he
    simp only [map_sub,derivative_mul,derivative_ofNat,ht,derivative_C] at hv
    linear_combination -hv
  have hn : g ≠ 0 := by
    intro h
    rw [h,map_zero,mul_zero,mul_zero,sub_self] at he
    exact C_ne_zero.mpr hj he.symm
  have h₃ : derivative (derivative (derivative f)) = 0 := by
    have hv := congrArg derivative h₂
    rw [derivative_mul,derivative_mul,ht] at hv
    apply mul_right_cancel₀ hn
    linear_combination hv
  have he' : derivative (derivative f)*X^2-2*derivative f*X+2*(f-C (f.eval 0)) = 0 := by
    generalize hx : derivative (derivative f)*X^2-2*derivative f*X+2*(f-C (f.eval 0)) = T
    have hz : derivative T = 0 := by
      rw [← hx]
      simp only [map_add,map_sub,derivative_mul,derivative_ofNat,derivative_X,derivative_C,
        derivative_pow,h₃]
      norm_num [map_ofNat]
      ring
    rw [eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hz),coeff_zero_eq_eval_zero,
      ← hx]
    simp
  have hm := congrArg (Polynomial.eval b) he'
  simp [h₀,h₁] at hm
  have hh : (derivative (derivative f)).eval b*b = 2*(derivative f).eval b := by
    apply mul_right_cancel₀ hb
    linear_combination hm
  have h' : derivative (derivative f)*X-derivative f = C (-(derivative f).eval 0) := by
    have hz : derivative (derivative (derivative f)*X-derivative f) = 0 := by
      rw [map_sub,derivative_mul,h₃,derivative_X]; ring
    rw [eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hz),coeff_zero_eq_eval_zero]
    simp
  have hm' := congrArg (Polynomial.eval b) h'
  have hu := congrArg (Polynomial.eval 0) he
  have hv := congrArg (Polynomial.eval b) he
  simp only [eval_sub,eval_mul,eval_C,eval_X,eval_ofNat,h₀,h₁,mul_zero,zero_mul,zero_sub] at hu hv hm'
  have hp := left_ne_zero_of_mul (neg_ne_zero.mp (hu.trans_ne hj))
  apply mul_left_cancel₀ hp
  linear_combination -hu + hv + g.eval b*(hm'-hh)

end J2.DoubleRim
