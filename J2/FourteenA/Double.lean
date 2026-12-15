module

public import J2.FourteenA.Model

/-! # Ruling out the repeated parameter using the inverse on the whole factor -/

@[expose] public section
noncomputable section
namespace J2.FourteenA
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n : ℕ}

variable [CharZero K] [CharP (ResidueField O) 5] (h : Data s t)

theorem Data.sparse_derivative :
    (C s.u*h.V).map red = C 2*X^9+X^4 := by
  let L := C s.u*h.V
  have he : derivative h.P = C 5*L := by rw [h.deriv,map_mul,mul_assoc]
  have hi (i : ℕ) := congrArg (fun f => coeff f i) he
  simp only [coeff_derivative,coeff_C_mul] at hi
  have h₄ : L.coeff 4 = h.P.coeff 5 := by
    apply mul_left_cancel₀ (by norm_num : (5:O) ≠ 0)
    have hh := hi 4
    norm_num at hh
    linear_combination -hh
  have h₉ : L.coeff 9 = 2 := by
    apply mul_left_cancel₀ (by norm_num : (5:O) ≠ 0)
    have hh := hi 9
    rw [show 9+1 = 10 by rfl,← h.degree,h.monic.coeff_natDegree] at hh
    push_cast at hh
    linear_combination -hh
  change L.map red = _
  ext i
  rw [coeff_map,coeff_add,coeff_C_mul_X_pow,coeff_X_pow]
  by_cases h1 : i = 9
  · subst i; norm_num [h₉,map_ofNat]
  by_cases h2 : i = 4
  · subst i
    rw [h₄,← coeff_map,h.reduction]
    norm_num [coeff_X_pow,coeff_C]
  rw [ite_eq_right h1,ite_eq_right h2,add_zero]
  by_cases h3 : 9 < i
  · rw [coeff_eq_zero_of_natDegree_lt (((natDegree_C_mul_le ..).trans h.degree_V).trans_lt h3),map_zero]
  let := h.low_char
  have hh := silent (i := i+1) h.aligned (by omega)
  rw [coeff_map] at hh
  have hu := cut_unit h.ra ((dvd_pow_self h.a (by decide : 5 ≠ 0)).trans (vanish.mp hh))
  rw [add_mul,coeff_add,coeff_X_mul,coeff_C_mul,map_add,map_mul,h.ra,zero_mul,add_zero] at hu
  unfold L
  rw [coeff_C_mul,map_mul,hu,mul_zero]

include h in
theorem Data.distinct : t ≠ -1 := by
  intro ht
  have hi : h.P ∣ (C s.u*h.V)*(X*((X+C h.a)*s.G))-C s.u := by
    rw [mul_assoc,← mul_sub_one]
    exact dvd_mul_of_dvd_right h.inverse _
  have hh := map_dvd ((evalRingHom (2:E)).comp (Polynomial.mapRingHom red)) hi
  change (h.P.map red).eval 2 ∣ ((_ : O[X]).map red).eval 2 at hh
  rw [Polynomial.map_sub,Polynomial.map_mul,h.sparse_derivative,h.reduction,eval_sub,eval_mul,
    map_C,eval_C] at hh
  have hp : (X^10+X^5+C t).eval (2:E) = 0 := by
    rw [ht,eval_add,eval_add,eval_pow,eval_pow,eval_X,eval_C]
    linear_combination 211*five E
  have hv : (C (2:E)*X^9+X^4).eval (2:E) = 0 := by
    rw [eval_add,eval_mul,eval_C,eval_pow,eval_pow,eval_X]
    linear_combination 208*five E
  rw [hp,hv,zero_mul,zero_sub,zero_dvd_iff,neg_eq_zero] at hh
  exact s.unit hh

end J2.FourteenA
