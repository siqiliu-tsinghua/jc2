module

public import J2.Octuple380.Correct

/-! # The quotient controlling the second variation -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

variable [CharZero K]

theorem System.response (h : System A D B I W H J a b) :
    ∃ U, U.natDegree = 19 ∧ U.coeff 0 = b ∧ resp A D B I = C J*X^2*U := by
  obtain ⟨P,hP⟩ := h.cube
  have hd := h.corrected_degree
  rw [hP] at hd
  have hn : P ≠ 0 := by intro e; simp [e] at hd
  rw [natDegree_X_pow_mul _ hn] at hd
  refine ⟨C J⁻¹*(X*P)+C b,?_,by simp,?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt (by
      rw [natDegree_C_mul (inv_ne_zero h.jn),natDegree_X_mul hn,natDegree_C]; omega),
      natDegree_C_mul (inv_ne_zero h.jn),natDegree_X_mul hn]
    omega
  rw [corrected,sub_eq_iff_eq_add] at hP
  rw [hP,map_mul,mul_add,← mul_assoc, mul_right_comm (C J) (X^2),← map_mul C J J⁻¹,
    mul_inv_cancel₀ h.jn,map_one]
  ring

def forcing (A B W : K[X]) (a b : K) :=
  A^2*(C b^2+2*C a*X)-4*C b*X*A*B+(3*B^2-2*A*W)*X^2

omit [CharZero K] in
theorem System.low_eq (h : System A D B I W H J a b)
    (hl : L = aux A D B I W H - C u*A^3) :
    br 1 3 A L = C J*forcing A B W a b := by
  have he := h.two
  rw [hl]
  norm_num [br,forcing,derivative_mul,derivative_pow,map_ofNat] at he ⊢
  linear_combination he

theorem System.low_cube (h : System A D B I W H J a b)
    (hl : L = aux A D B I W H - C u*A^3) : X^3 ∣ L := by
  have h₀ := congrArg (fun T : K[X] => T.coeff 0) (h.low_eq hl)
  have h₁ := congrArg (fun T : K[X] => T.coeff 1) (h.low_eq hl)
  have h₂ := congrArg (fun T : K[X] => T.coeff 2) (h.low_eq hl)
  have hh (P Q : K[X]) (i : ℕ) : (P*Q).coeff i =
      ∑ j ∈ Finset.range (i+1), P.coeff j*Q.coeff (i-j) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i*Q.coeff j)]
  simp only [br,forcing,pow_two,mul_assoc,coeff_sub,coeff_add,hh,Finset.sum_range_succ,
    Finset.sum_range_zero,coeff_derivative] at h₀ h₁ h₂
  have hz : L.coeff 0 = 0 := by
    norm_num [h.a0,h.linear] at h₀
    exact h₀
  have ho : L.coeff 1 = 0 := by
    norm_num [h.a0,hz] at h₁
    apply mul_left_cancel₀ (mul_ne_zero (show (2 : K) ≠ 0 by norm_num) h.linear)
    linear_combination -h₁
  have ht : L.coeff 2 = 0 := by
    norm_num [h.a0,hz,ho,h.foot] at h₂
    apply mul_left_cancel₀ h.linear
    linear_combination -h₂
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  interval_cases i <;> assumption

omit [CharZero K] in
theorem System.quotient (h : System A D B I W H J a b)
    (hl : L = aux A D B I W H - C u*A^3)
    (hr : resp A D B I = C J*X^2*U) :
    ∃ V, A*V = L + C J*X^2*derivative A*U^2 := by
  have he := h.angle
  norm_num [br] at he
  rw [resp] at hr
  refine ⟨3*A*H-4*B*I-5*W*D-C u*A^2+
    (B+derivative A*U)*(3*I-3*derivative D*U)+3*derivative A*U^2*derivative D,?_⟩
  rw [hl,aux]
  linear_combination (B+derivative A*U)*hr - B*U*he

end J2.Octuple380
