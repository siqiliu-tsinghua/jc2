module

public import J2.LightEight.Boundary

/-! # Normalize the degree-six clock at both ends of the span -/

@[expose] public section
noncomputable section
namespace J2.SexticClock
open Polynomial DoubleSeven LightEight

variable {K : Type*} [Field K] {A B L M P Q T f₀ : K[X]}
    {x a b c d e f g h u v w r s t j z : K} {n : ℕ}
open TwoTwentyEight hiding Twin

def V (K : Type*) [Field K] : K[X] := 2*X-1

theorem derivative_span (K : Type*) [Field K] : derivative (span K) = V K := by
  simp [span,V,derivative_mul]
  ring

theorem derivative_V (K : Type*) [Field K] : derivative (V K) = 2 := by
  simp [V,derivative_mul]

theorem square_V (K : Type*) [Field K] : V K^2 = 1+4*span K := by
  rw [V,span]
  ring

def clock (A B : K[X]) :=
  17*V K*A*B-span K*derivative A*B-4*span K*A*derivative B

structure Normal (x : K) (A B : K[X]) : Prop where
  da : A.natDegree ≤ 6
  db : B.natDegree ≤ 7
  zero : A.eval 0 = 1
  one : A.eval 1 = 1
  left : (derivative A).eval 0 = -x
  right : (derivative A).eval 1 = x
  equation : clock A B = 17

theorem normalize (h : Sextic f₀ M) (g : Boundary M x) (ht : T.natDegree = 7)
    (he : 17*derivative (span K)*M*T-span K*derivative M*T-4*span K*M*derivative T = 1) :
    ∃ A B, Normal x A B := by
  have hc : C (M.eval 0)⁻¹*C (17*M.eval 0) = 17 := by
    rw [← map_mul,mul_left_comm,inv_mul_cancel₀ h.left,mul_one,map_ofNat]
  refine ⟨C (M.eval 0)⁻¹*M,C (17*M.eval 0)*T,(natDegree_C_mul_le _ _).trans h.degree.le,
    (natDegree_C_mul_le _ _).trans ht.le,?_,?_,?_,?_,?_⟩
  · simp [h.left]
  · simp [← g.same,h.left]
  · have hd := neg_eq_iff_eq_neg.mp g.left
    simp [derivative_mul,hd,h.left,mul_comm]
  · simp [derivative_mul,g.right,← g.same,h.left,mul_left_comm]
  · rw [derivative_span] at he
    simp only [clock,derivative_mul,derivative_C,zero_mul,zero_add]
    calc
      _ = (C (M.eval 0)⁻¹*C (17*M.eval 0))*
          (17*V K*M*T-span K*derivative M*T-4*span K*M*derivative T) := by ring
      _ = 17 := by rw [he,hc,mul_one]

theorem Normal.ends [CharZero K] (o : Normal x A B) : B.eval 0 = -1 ∧ B.eval 1 = 1 ∧
    (derivative B).eval 0 = (derivative B).eval 1 := by
  have h₀ := congrArg (eval 0) o.equation
  have h₁ := congrArg (eval 1) o.equation
  norm_num [clock,V,span,o.zero,o.one] at h₀ h₁
  have h : B.eval 0 = -1 := by linear_combination -h₀/17
  have g : B.eval 1 = 1 := h₁
  refine ⟨h,g,?_⟩
  have hh := congrArg derivative o.equation
  simp only [clock,derivative_mul,derivative_sub,derivative_ofNat,derivative_span,derivative_V,
    zero_mul,zero_add] at hh
  have a := congrArg (eval 0) hh
  have b := congrArg (eval 1) hh
  norm_num [o.zero,o.one,o.left,o.right,h,g,span,V] at a b
  linear_combination -(a+b)/13

end J2.SexticClock
