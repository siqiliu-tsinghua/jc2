module

public import J2.SevenPair.Mother
public import J2.Univariate.Euler

/-! # The degree-eight constraint on the relative amplitude from the clock -/

@[expose] public section
noncomputable section
namespace J2.SevenPair
open Polynomial Residue Poles TwoTwentyEight

variable {K : Type*} [Field K] {P Q R H A B Z : Plane K} {f M T W : Polynomial K}
    {J a b z ε u v w : K} {i j k l n : ℕ}

def operator (w : K) (T : Polynomial K) :=
  X^1*eulerOp 22 3 T - eulerOp 11 3 T +
    C w*(X^2*eulerOp 21 3 T - X^1*eulerOp 10 3 T)

theorem operator_eq (w : K) (T : Polynomial K) :
    operator w T = 11*derivative (span K)*(1+C w*X)*T -
      span K*C w*T - 3*span K*(1+C w*X)*derivative T := by
  unfold span operator eulerOp
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_one]
  norm_num
  ring

def octic (w : K) :=
  5*w^8-4*w^7+8*w^6-28*w^5+350*w^4+1820*w^3+2912*w^2+1976*w+494

set_option maxHeartbeats 1500000 in
theorem operator_octic [CharZero K] (he : operator w T = 1) (hd : T.natDegree = 7) :
    octic w = 0 := by
  have r (i : ℕ) := congrArg (fun p : Polynomial K => p.coeff i) he
  have h₀ := r 0
  have h₁ := r 1
  have h₂ := r 2
  have h₃ := r 3
  have h₄ := r 4
  have h₅ := r 5
  have h₆ := r 6
  have h₇ := r 7
  have h₈ := r 8
  have hz := coeff_eq_zero_of_natDegree_lt (p := T) (n := 8) (by omega)
  norm_num [operator,coeff_X_pow_mul',coeff_one,coeff_eulerOp,hz] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  unfold octic
  linear_combination - (5*w^8-4*w^7+8*w^6-28*w^5+350*w^4+1820*w^3+2912*w^2+1976*w+494)*h₀ +
    (11*w^7-11*w^6+33*w^5-385*w^4-1925*w^3-3003*w^2-2002*w-494)/2*h₁ -
    (44*w^6-66*w^5+660*w^4+3080*w^3+4620*w^2+3003*w+728)/7*h₂ +
    5*(22*w^5-110*w^4-440*w^3-616*w^2-385*w-91)/14*h₃ -
    (110*w^4+220*w^3+264*w^2+154*w+35)/7*h₄ + (110*w^3+66*w^2+33*w+7)/14*h₅ -
    (44*w^2+11*w+2)/7*h₆ + (11*w+1)/2*h₇ - 5*h₈

theorem Linear.octic_zero [CharZero K] [IsAlgClosed K] (d : Linear f a)
    (h : Pair P Q f J) : octic a⁻¹ = 0 := by
  have ha : a ≠ 0 := by simpa using d.left
  obtain ⟨T,hd,he⟩ := d.reduce h.toFace (by decide) h.simple
  have ht : T.natDegree = 7 := by omega
  apply operator_octic (T := C a*T) _ (by rw [natDegree_C_mul ha,ht])
  have hi : C a*C a⁻¹ = (1 : Polynomial K) := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  norm_num [derivative_add,derivative_X,derivative_C] at he
  rw [operator_eq,derivative_C_mul]
  linear_combination he + (11*derivative (span K)*X*T-span K*T-3*span K*X*derivative T)*hi

end J2.SevenPair
