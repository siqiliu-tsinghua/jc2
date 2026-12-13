module

public import J2.TwoTwenty.Reduction
public import J2.Good.Pair

/-! # The contraction identity excludes both constant-ratio families -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] {a b : K} {k : ℕ}

local notation "L" => Good.linear
local notation "Φ" => frobenius K 31

theorem coeff_linear (a : K) (n i : ℕ) :
    (L a^n).coeff i = n.choose i * a^i := by
  have he : L a^n = Good.dilate a ((1+X)^n) := by simp [Good.linear]
  rw [he,Good.coeff_dilate,coeff_one_add_X_pow]

theorem contract_linear (a : K) (hk : k < 31) : contract 31 (L a^k) = 1 := by
  ext i
  rw [coeff_contract (by decide),coeff_linear]
  by_cases hi : i = 0
  · simp [hi]
  rw [Nat.choose_eq_zero_of_lt (by omega : k < i*31),Nat.cast_zero,zero_mul,coeff_one,
    ite_eq_right hi]

variable [CharP K 31]

theorem frob_linear (a : K) : (L a).map Φ = L (a^31) := by
  simp [Good.linear,frobenius_def]

theorem no_unit (ha : a ≠ 0) (he : (L a).map Φ = 1) : False := by
  have hh := congrArg (fun f => coeff f 1) he
  simp [Good.linear,ha] at hh

theorem Special.small (ha : a ≠ 0) (h : Special (L a^3) (L a^4) (L a^12)) : False := by
  have hz : L (0:K) = 1 := by simp [Good.linear]
  have hh := h.test 0 (by rw [hz]; ring)
  rw [hz,Polynomial.map_one,one_pow,mul_one,
    show (L a^3)^3*(L a^4)^27 = L a^24*(L a^3)^31 by ring,
    Good.contract_mul_power (by decide),contract_linear _ (by decide),one_mul,
    Polynomial.map_pow,Polynomial.map_pow,pow_succ _ 3] at hh
  have hn : (L a).map Φ ≠ 0 := by rw [frob_linear]; exact Good.linear_ne _
  apply no_unit ha
  apply mul_left_cancel₀ (pow_ne_zero 3 hn)
  rw [mul_one,hh.symm]

theorem Special.large_contraction (h : Special (L a^9*L b^3) (L a^12*L b^4)
    (L a^5*L b^12)) :
    contract 31 (L a^10*L b^24)*(L a).map Φ = (L b).map Φ := by
  have hh := h.test a (by ring)
  rw [show (L a^9*L b^3)^3*(L a^12*L b^4)^27 =
    L a^10*L b^24*(L a^11*L b^3)^31 by ring,Good.contract_mul_power (by decide)] at hh
  simp only [Polynomial.map_pow,Polynomial.map_mul] at hh
  have ha : (L a).map Φ ≠ 0 := by rw [frob_linear]; exact Good.linear_ne _
  have hb : (L b).map Φ ≠ 0 := by rw [frob_linear]; exact Good.linear_ne _
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 12 ha) (pow_ne_zero 3 hb))
  linear_combination hh

theorem factor_agree {P : Polynomial K} (ha : a ≠ 0) (hh : P*(L a).map Φ = (L b).map Φ) :
    a = b := by
  rw [frob_linear,frob_linear] at hh
  have hn : a^31 ≠ 0 := pow_ne_zero _ ha
  have he := congrArg (eval (-(a^31)⁻¹)) hh
  simp only [Good.linear,eval_mul,eval_add,eval_one,eval_C,eval_X,mul_neg,
    mul_inv_cancel₀ hn,add_neg_cancel,mul_zero] at he
  have hb : b^31*(a^31)⁻¹ = 1 := by linear_combination he
  apply (frobenius K 31).injective
  change a^31 = b^31
  linear_combination -a^31*hb + b^31*(mul_inv_cancel₀ hn)

theorem Special.large (ha : a ≠ 0)
    (h : Special (L a^9*L b^3) (L a^12*L b^4) (L a^5*L b^12)) : False := by
  have hh := h.large_contraction
  obtain rfl := factor_agree ha hh
  rw [show L a^10*L a^24 = L a^3*L a^31 by ring,Good.contract_mul_power (by decide),
    contract_linear _ (by decide),one_mul] at hh
  apply no_unit ha
  have hn : (L a).map Φ ≠ 0 := by rw [frob_linear]; exact Good.linear_ne _
  apply mul_right_cancel₀ hn
  rw [one_mul,hh]

end J2.TwoTwenty
