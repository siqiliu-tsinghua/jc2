module

public import J2.CoupledNines.Points

/-! # The sixth-degree clock determines the ratio of both quadratic values -/

@[expose] public section
noncomputable section
namespace J2.CoupledNines
open Polynomial Poles

variable {K : Type*} [Field K] {P Q H R T U V W : Plane K} {f g F G L S : K[X]}
    {u v w z a b c d p q x y t J : K} {i j k m n : ℕ}

variable [CharZero K]

theorem eliminate {A B C : K} (ha : A ≠ 0) (hd : d ≠ 0)
    (h₄ : A*c+5*A*t+4*B = 0)
    (h₃ : 4*A*c*t+2*A*d+5*B*c+B*t+8*C = 0)
    (h₂ : 3*A*d*t+6*B*d+9*C*c-3*C*t = 0)
    (h₁ : -B*d*t-4*C*c*t+10*C*d = 0) :
    d^2+(t^2+c*t+d)^2 = 10*d*(t^2+c*t+d) := by
  have hr : -15*(c+t)*(-3*c^2-2*c*t+8*d+t^2) = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination 32*h₂-(-45*c^2+6*c*t+48*d+3*t^2)*h₄-(36*c-12*t)*h₃
  have hs : -10*(2*c^3*t-5*c^2*d+4*c^2*t^2-14*c*d*t+2*c*t^3+8*d^2-9*d*t^2) = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination 32*h₁-(20*c^2*t-50*c*d+4*c*t^2-18*d*t)*h₄-(-16*c*t+40*d)*h₃
  have hn : c+t ≠ 0 := by
    intro hz
    rw [eq_neg_of_add_eq_zero_left hz] at hs
    exact pow_ne_zero 2 hd (by linear_combination -hs/80)
  apply mul_left_cancel₀ hn
  linear_combination -(3*(c+t)/20)*hs - ((c+t)*t/15-d/6)*hr

omit [CharZero K] in
theorem convolution (p q : K[X]) (n : ℕ) :
    (p*q).coeff n = ∑ i ∈ Finset.range (n+1), p.coeff i*q.coeff (n-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i*q.coeff j)]

set_option maxHeartbeats 1200000 in
theorem spacing_aux (hd : d ≠ 0) (hs : S.natDegree = 2)
    (he : 3*((5*derivative (X*(X-C t))*(X^2+C c*X+C d)-
        X*(X-C t)*derivative (X^2+C c*X+C d))*S-
        4*(X*(X-C t))*(X^2+C c*X+C d)*derivative S) = 1) :
    d^2+(t^2+c*t+d)^2 = 10*d*(t^2+c*t+d) := by
  have hv : S.coeff 2 ≠ 0 := by
    rw [← hs,coeff_natDegree,leadingCoeff_ne_zero]
    exact ne_zero_of_natDegree_gt (by omega : 0 < S.natDegree)
  have ht : ∀ n : ℕ, 2 < n → S.coeff n = 0 :=
    fun _ h => coeff_eq_zero_of_natDegree_lt (hs.trans_lt h)
  have hh (i : ℕ) := congrArg (fun A : K[X] => A.coeff i) he
  apply eliminate hv (B := S.coeff 1) (C := S.coeff 0) hd
  · have hl := hh 4
    norm_num [coeff_add,coeff_sub,coeff_ofNat_mul,convolution,Finset.sum_range_succ,
      coeff_X_pow,coeff_C,coeff_X,coeff_one,coeff_derivative,ht] at hl
    linear_combination hl
  · have hl := hh 3
    norm_num [coeff_add,coeff_sub,coeff_ofNat_mul,convolution,Finset.sum_range_succ,
      coeff_X_pow,coeff_C,coeff_X,coeff_one,coeff_derivative,ht] at hl
    linear_combination hl
  · have hl := hh 2
    norm_num [coeff_add,coeff_sub,coeff_ofNat_mul,convolution,Finset.sum_range_succ,
      coeff_X_pow,coeff_C,coeff_X,coeff_one,coeff_derivative,ht] at hl
    linear_combination hl
  · have hl := hh 1
    norm_num [coeff_add,coeff_sub,coeff_ofNat_mul,convolution,Finset.sum_range_succ,
      coeff_X_pow,coeff_C,coeff_X,coeff_one,coeff_derivative,ht] at hl
    linear_combination hl

theorem Orders.spacing (h : Orders f b p q 9 3) (hf : f.Monic) (hd : f.natDegree = 24)
    (hc : Clock 3 12 f g 1) :
    (-(p*q))^2+((b-p)*(b-q))^2 = -10*(-(p*q))*((b-p)*(b-q)) := by
  obtain ⟨S,hs,he⟩ := h.clock hf hd hc
  have hw := reduce he
  rw [show (X-C p)*(X-C q) = X^2+C (-(p+q))*X+C (p*q) by
    rw [map_neg,map_add,map_mul]; ring] at hw
  linear_combination spacing_aux (mul_ne_zero h.left h.right) hs hw

end J2.CoupledNines
