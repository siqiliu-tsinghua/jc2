module

public import J2.Eleven.Normalize

/-! # The second angular equation at a binomial reduction

After squaring the first variation the necessary comparison has degree
at most 12. Both possible binomial reductions make it divisible by
the square of a degree-seven polynomial.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {A U : Polynomial K} {r s t b : K}

def constraint {R : Type*} [CommRing R] (A U : Polynomial R) (r s t b : R) :=
  let D := derivative A
  5*(C r*X^2+2*C s*X+C t)*(3*A*derivative D-2*D^2) +
  10*(C r*X+2*C s+3*C b)*A*D +
  6*A*((5*X*D-6*A)*U-3*X*A*derivative U)

def base (d a : ℕ) : Polynomial K := X^d * (X+1)^a

def quotient (d : K) (U : Polynomial K) (r s t b : K) : Polynomial K :=
  let H := X*(X+1)
  let D := 9*X+C d
  let W := 72*X^2+16*C d*X+C (d*(d-1))
  5*(C r*X^2+2*C s*X+C t)*(3*W-2*D^2) +
  10*(C r*X+2*C s+3*C b)*H*D +
  6*H*((5*X*D-6*H)*U-3*X*H*derivative U)

theorem base_diff (d a : ℕ) (hd : 0 < d) (ha : 0 < a) (hs : d+a = 9) :
    let T := base (K := K) (d-1) (a-1)
    let A := base (K := K) d a
    A = T*(X*(X+1)) ∧ derivative A = T*(9*X+(d:Polynomial K)) ∧
    A*derivative (derivative A) = T^2*(72*X^2+16*(d:Polynomial K)*X+C ((d:K)*(d-1))) := by
  intro T A
  have hsum : (d:Polynomial K)+a = 9 := by rw [← Nat.cast_add,hs]; norm_num
  have hA : A = T*(X*(X+1)) := by
    unfold A T base
    conv_lhs =>
      rw [← Nat.sub_add_cancel hd,← Nat.sub_add_cancel ha,pow_succ,pow_succ]
    ring
  have hD : derivative A = T*(9*X+(d:Polynomial K)) := by
    have hx := scaled_derivative_pow (X:Polynomial K) d
    have hy := scaled_derivative_pow (X+1:Polynomial K) a
    rw [derivative_X,mul_one] at hx
    rw [map_add,derivative_X,derivative_one,add_zero,mul_one] at hy
    apply mul_left_cancel₀ (show (X:Polynomial K)*(X+1) ≠ 0 from
      mul_ne_zero X_ne_zero (by simpa using (X_add_C_ne_zero (1:K))))
    rw [mul_left_comm _ T,← mul_assoc T,← hA]
    unfold A base
    rw [derivative_mul]
    linear_combination (X+1)^(a+1)*hx + X^(d+1)*hy + X^(d+1)*(X+1)^a*hsum
  refine ⟨hA,hD,?_⟩
  have he := congrArg derivative hA
  rw [hD,derivative_mul,derivative_mul,map_add,derivative_X,derivative_one] at he
  rw [hD,derivative_mul,map_add,derivative_mul,derivative_X,derivative_ofNat,
    derivative_natCast,hA,map_mul,map_sub,map_one,map_natCast]
  linear_combination -T*(9*X+(d:Polynomial K))*he

theorem factor (d a : ℕ) (hd : 0 < d) (ha : 0 < a) (hs : d+a = 9)
    (U : Polynomial K) (r s t b : K) :
    constraint (base d a) U r s t b = base (d-1) (a-1)^2*quotient (d:K) U r s t b := by
  obtain ⟨h₁,h₂,h₃⟩ := base_diff (K := K) d a hd ha hs
  unfold constraint quotient
  dsimp only
  rw [mul_assoc (3:Polynomial K),h₃,h₂,h₁,map_natCast]
  ring

end J2.Eleven
