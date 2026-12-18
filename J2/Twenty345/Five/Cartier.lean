module

public import J2.Twenty345.Five.Move

/-! # Coefficients of the logarithmic derivative in degrees congruent to four -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Five
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {F : Type*} [Field F] [CharP F 5] {G U V E : Polynomial F} {z w r : F} {j : ℕ}

theorem exact_zero (P : F[X]) (k : ℕ) :
    (derivative P).coeff (k*5+4) = 0 := by
  rw [coeff_derivative,← Nat.cast_add_one,(CharP.cast_eq_zero_iff F 5 _).mpr
    (show 5 ∣ k*5+4+1 by omega),mul_zero]

omit [CharP F 5] in
theorem cross_terms (P Q : F[X]) :
    derivative (P+Q)*(P+Q)^4 = derivative P*P^4+derivative Q*Q^4+
      derivative (P^4*Q+2*P^3*Q^2+2*P^2*Q^3+P*Q^4) := by
  norm_num [derivative_pow,derivative_mul,map_ofNat]
  ring

theorem cartier (G : F[X]) (k : ℕ) :
    (derivative G*G^4).coeff (k*5+4) = ((k:F)+1)*(G.coeff (k+1))^5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction G using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [cross_terms,coeff_add,coeff_add,exact_zero,add_zero,hp,hq,coeff_add,add_pow_char,mul_add]
  | monomial n b =>
    rcases n with _|n
    · simp
    rw [← C_mul_X_pow_eq_monomial,derivative_C_mul,derivative_X_pow_succ]
    have he : C b*(C (↑n+1:F)*X^n)*(C b*X^(n+1))^4 =
        C ((↑n+1:F)*b^5)*X^(n*5+4) := by rw [map_mul,map_pow]; ring
    rw [he,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    by_cases hn : k = n
    · subst k;simp
    rw [ite_eq_right (by omega),ite_eq_right (by omega),zero_pow (by decide : 5 ≠ 0),mul_zero]

theorem coeff_fifth (G : F[X]) (n : ℕ) :
    (G^5).coeff n = if 5 ∣ n then G.coeff (n/5)^5 else 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← map_frobenius_expand 5,coeff_map,coeff_expand (by decide)]
  split <;> simp [frobenius_def]

theorem fifth_product (G : F[X]) (hu : U.natDegree ≤ 4) (k : ℕ) :
    (G^5*U).coeff (k*5+4) = (G.coeff k)^5*U.coeff 4 := by
  conv_lhs => rw [U.as_sum_range_C_mul_X_pow' (show U.natDegree < 5 by omega),Finset.mul_sum,
    finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem 4 (by decide)]
  · rw [← mul_assoc,coeff_mul_X_pow',ite_eq_left (by omega),Nat.add_sub_cancel,coeff_mul_C,
      coeff_fifth,ite_eq_left (dvd_mul_left _ _),Nat.mul_div_cancel _ (by decide)]
  intro i hi hn
  rw [Finset.mem_range] at hi
  rw [← mul_assoc,coeff_mul_X_pow',ite_eq_left (by omega),coeff_mul_C,coeff_fifth,
    ite_eq_right (by omega),zero_mul]

end J2.Twenty345.Five
