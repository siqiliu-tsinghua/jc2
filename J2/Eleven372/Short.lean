module

public import J2.Eleven372.Clock
public import J2.Eleven372.Rows

/-! # Normalizing the quintic left by the clock -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {a b t : K} {G : K[X]}

namespace Mother

def excess (t : K) :=
  X^8+C (8*t)*X^7+C (27*t^2-t)*X^6+C (50*t^3-6*t^2)*X^5+
    C (55*t^4-15*t^3)*X^4+C (36*t^5-20*t^4)*X^3+C (13*t^6-15*t^5)*X^2+
    C (2*t^7-6*t^6)*X-C (t^7)

omit [CharZero K] [IsAlgClosed K] in
theorem excess_formula (a t : K) :
    (C a*X+C (a*t))^6*(C a*X^2+2*C (a*t)*X-C (a*t)) = C (a^7)*excess t := by
  simp only [excess,map_mul,map_sub,map_pow,map_ofNat]
  ring

omit [IsAlgClosed K] in
theorem nonsymmetric (hb : b ≠ 0) (hd : G.natDegree ≤ 5)
    (he : operator (base K) (light a b) G =
      (C a*X+C b)^6*(C a*X^2+2*C b*X-C b)+C t) : a ≠ 0 := by
  rintro rfl
  simp only [map_zero,zero_mul,zero_add] at he
  have hz : G = 0 := by
    by_contra hn
    have hl := operator_degree 0 b (show G.natDegree < 12 by omega) hn
    rw [he] at hl
    have hu : ((C b)^6*(2*C b*X-C b)+C t).natDegree ≤ 1 := by compute_degree!
    omega
  have hh := congrArg derivative he
  simp only [hz,operator,derivative_zero,mul_zero,sub_zero,← map_pow,derivative_C,
    derivative_add,derivative_mul,derivative_sub,derivative_X,derivative_ofNat,
    zero_mul,zero_add,mul_one,sub_zero] at hh
  have hc := congrArg (eval 0) hh
  simp [hb] at hc

omit [CharZero K] [IsAlgClosed K] in
theorem short (ha : a ≠ 0) (hd : G.natDegree ≤ 5)
    (he : operator (base K) (light a (a*t)) G =
      (C a*X+C (a*t))^6*(C a*X^2+2*C (a*t)*X-C (a*t))+C b) :
    ∃ (D : K[X]) (c : K), D.natDegree ≤ 5 ∧
      operator (base K) (light a (a*t)) D = 21*excess t+C c := by
  rw [excess_formula] at he
  let k := 21/a^7
  have hk : k*a^7 = 21 := div_mul_cancel₀ _ (pow_ne_zero _ ha)
  refine ⟨C k*G,k*b,(natDegree_C_mul_le ..).trans hd,?_⟩
  rw [show operator (base K) (light a (a*t)) (C k*G) =
      C k*operator (base K) (light a (a*t)) G by
    unfold operator;rw [derivative_C_mul]; ring]
  rw [he,mul_add,← mul_assoc,← map_mul,hk,map_ofNat,map_mul]

end Mother

end J2.Eleven372
