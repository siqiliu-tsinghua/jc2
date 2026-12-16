module

public import J2.TwoQuintics.Pair
public import J2.TwoTwentyEight.Operator

/-! # Elimination of the two simple roots in the reduced clock -/

@[expose] public section
noncomputable section
namespace J2.TwoQuintics
open Polynomial Residue Poles MomentOrder TwoTwentyEight

variable {K : Type*} [Field K] {P Q R : Plane K} {f M T : K[X]} {a b z J : K}

def clockRow (a b : K) (T : K[X]) :=
  X^1*eulerOp 14 3 T - eulerOp 7 3 T +
    C a*(X^2*eulerOp 13 3 T - X^1*eulerOp 6 3 T) +
    C b*(X^3*eulerOp 12 3 T - X^2*eulerOp 5 3 T)

theorem row_eq (a b : K) (T : K[X]) :
    clockRow a b T = 7*derivative (span K)*quadratic a b*T-
      span K*derivative (quadratic a b)*T-3*span K*quadratic a b*derivative T := by
  unfold span quadratic clockRow eulerOp
  simp only [derivative_mul,derivative_sub,derivative_one,derivative_add,derivative_C,
    derivative_X,derivative_pow]
  norm_num [map_ofNat]
  ring

def position (z : K) := z^6-21*z^5+273*z^4-1958*z^3+273*z^2-21*z+1

variable [CharZero K]

theorem eliminate (h : -36*a^2+18*a*z-126*a-6*z^2+76*z-114 = 0)
    (g : 42*a*z = -z^3+21*z^2-63*z-1) : position z = 0 := by
  unfold position
  linear_combination -49*z^2*h +
    ((18*z-126)*42*z/36 - (42*a*z+(-z^3+21*z^2-63*z-1)))*g

set_option maxHeartbeats 800000 in
theorem clock_position (ht : T.natDegree = 4) (he : clockRow a b T = 1) :
    position (1+a+b) = 0 := by
  have h i := congrArg (fun p : K[X] => p.coeff i) he
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have z5 : T.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have z6 : T.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  norm_num [clockRow,coeff_X_pow_mul',coeff_eulerOp,coeff_one,z5,z6] at h0 h1 h2 h3 h4 h5 h6
  have c0 : T.coeff 0 = -1/7 := by linear_combination -h0/7
  rw [c0] at h1 h2 h3
  have c1 : T.coeff 1 = (3*a-7)/14 := by linear_combination -h1/4
  rw [c1] at h2 h3 h4
  have c2 : T.coeff 2 = -(9*a^2-28*a-10*b+77)/14 := by linear_combination -h2
  rw [c2] at h3 h4 h5
  have c3 : T.coeff 3 = (21*a^2+3*a*b-77*a-35*b+308)/14 := by linear_combination h3/2
  rw [c3] at h4 h5 h6
  have c4 : T.coeff 4 = -(14*a^2+7*a*b+2*b^2-63*b+308)/14 := by linear_combination h4/5
  rw [c4] at h5 h6
  apply eliminate (a := a)
  · linear_combination h5
  linear_combination -(h5+h6)

variable [IsAlgClosed K]

theorem Twins.position_ratio (h : Twins P Q R f J) (hm : PairFactor f M 5 2) :
    ∃ z : K, M.eval 1 = z*M.eval 0 ∧ position z = 0 := by
  obtain ⟨T,ht,h₀⟩ := hm.reduce h.toFace (by decide) h.simple
  have hd : T.natDegree = 4 := by omega
  have he : 7*derivative (span K)*M*T-span K*derivative M*T-3*span K*M*derivative T = 1 := by
    norm_num at h₀
    linear_combination h₀
  let c := M.coeff 0
  have hc : c ≠ 0 := by simpa only [c,coeff_zero_eq_eval_zero] using hm.left
  let a := c⁻¹*M.coeff 1
  let b := c⁻¹
  have hu : C c*quadratic a b = M := by
    have ht := hm.monic.coeff_natDegree
    rw [hm.degree] at ht
    conv_rhs => rw [M.as_sum_range_C_mul_X_pow]
    rw [hm.degree]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,ht,quadratic,mul_add,
      mul_one,← mul_assoc,← map_mul,show c*a = M.coeff 1 by
        rw [show a = c⁻¹*M.coeff 1 from rfl,mul_inv_cancel_left₀ hc],
      show c*b = 1 from mul_inv_cancel₀ hc,map_one,c]
    ring
  have hn : M.eval 1 = (1+a+b)*M.eval 0 := by
    rw [← hu]
    simp [quadratic]
    ring
  refine ⟨1+a+b,hn,clock_position (T := C c*T) (by rw [natDegree_C_mul hc,hd]) ?_⟩
  rw [row_eq,derivative_C_mul]
  rw [← hu,derivative_C_mul] at he
  linear_combination he

end J2.TwoQuintics
