module

public import J2.ThreeEightyFour.HalfFactors

/-! # Short contracted equations in the two factorisations -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial Good

variable {K : Type*} [Field K] [CharP K 19]
    {f g l A B U V T : K[X]} {a b c d u v : K}

theorem twist_zero (h : f.coeff 0 = 1) : (twist f).coeff 0 = 1 := by
  rw [twist,coeff_map,h,map_one]

omit [CharP K 19] in
theorem contract_zero (h : f.coeff 0 = 1) : (contract 19 f).coeff 0 = 1 := by
  rw [coeff_contract (by decide : 19 ≠ 0),zero_mul,h]

theorem three_ne : (3 : K[X]) ≠ 0 := by
  have hn := natCast_nonzero (K := K) (by decide : 0 < 3) (by decide : 3 < 19)
  simpa only [map_ofNat,Nat.cast_ofNat] using C_ne_zero.mpr hn

omit [CharP K 19] in
theorem slope_same (h : A = B+C d*X^3) : slope A = slope B := by
  rw [h,slope,slope,derivative_add,derivative_mul,derivative_C,derivative_X_pow]
  rw [C_eq_natCast]
  norm_num
  ring

omit [CharP K 19] in
theorem slope_power (a : K) : slope (linear a^3) = 3*linear a^2 := by
  simp only [slope,linear,derivative_pow,derivative_add,derivative_one,derivative_C,
    derivative_mul,derivative_X,C_eq_natCast]
  norm_num
  ring

theorem short_cube (q : Cubics f g l A B) (ha : A = linear a^3)
    (hf : f = linear a^19*T) :
    twist T = twist B*(contract 19 (T^7))^2 := by
  obtain ⟨e,he⟩ := q.shift
  have hr := q.relation
  rw [Relation,← slope_same he,ha,slope_power,hf,
    show (linear a^19*T)^7 = T^7*(linear a^7)^19 by ring,contract_mul_power (by decide)] at hr
  unfold twist at hr
  simp only [Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_ofNat] at hr
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (three_ne (K := K)))
    (pow_ne_zero 23 (twist_ne (linear_ne a))))
  unfold twist
  linear_combination -hr

theorem cube_shape (q : Cubics f g l A B) [IsAlgClosed K] (ha : A = linear a^3)
    (hf : f = linear a^19*T) (ht : T.coeff 0 = 1) (dt : T.natDegree ≤ 4) :
    ∃ b : K, T = B*linear b^2 ∧ (T^7).coeff 19 = b^19 := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq ((T^7).coeff 19) (by decide : 0 < 19)
  refine ⟨b,?_,hb.symm⟩
  have hh : contract 19 (T^7) = twist (linear b) := by
    ext i
    rw [twist,coeff_map,coeff_contract (by decide : 19 ≠ 0)]
    match i with
    | 0 => rw [zero_mul,unit_origin_pow ht,linear_zero,map_one]
    | 1 => simp [linear,coeff_one,frobenius_def,hb]
    | i+2 =>
      rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow]; omega)]
      simp [linear,coeff_one]
  apply Polynomial.map_injective (frobenius K 19) (frobenius K 19).injective
  have hr := short_cube q ha hf
  rw [hh] at hr
  rw [Polynomial.map_mul,Polynomial.map_pow]
  exact hr

theorem short_seventh [IsAlgClosed K] (q : Cubics f g l A B) {E J : K[X]}
    (hf : f = A^7*T) (ht : T.coeff 0 = 1) (hb : B = E*U^2)
    (hv : T = E*V^2) (hj : slope B = 3*U*J) (h₀ : (V*J).coeff 0 = 1) :
    contract 19 (A^11*T^7) = twist (V*J) := by
  have hr := q.relation
  rw [Relation,hj,hf,hb,show (A^7*T)^7 = A^11*T^7*(A^2)^19 by ring,
    contract_mul_power (by decide)] at hr
  apply pow_injective (contract_zero (unit_origin_mul (unit_origin_pow q.a0 11)
    (unit_origin_pow ht 7))) (twist_zero h₀) (by decide : 0 < 2)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (three_ne (K := K)))
    (pow_ne_zero 7 (twist_ne (ne_zero q.a0)))) (twist_ne (ne_zero q.b0)))
  unfold twist at hr ⊢
  rw [hb,hv]
  rw [hv] at hr
  simp only [Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_ofNat] at hr ⊢
  linear_combination hr

end J2.ThreeEightyFour.Half
