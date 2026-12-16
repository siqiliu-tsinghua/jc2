module

public import J2.Fifteen37.Sites

/-! # Constraints on the two linear factors from the coefficient of order 37 -/

@[expose] public section
noncomputable section
namespace J2.Fifteen37
open Polynomial Good

variable {K : Type*} [Field K] {f g l u : K[X]} {a b t J : K}
    {i j k n : ℕ}
local notation "L" => Good.linear

private theorem small (a : K) (hk : k < 37) : contract 37 (L a^k) = 1 := by
  ext i
  rw [coeff_contract (by decide),ElevenFive.coeff_linear]
  by_cases hi : i = 0
  · simp [hi]
  rw [Nat.choose_eq_zero_of_lt (by omega : k < i*37),Nat.cast_zero,zero_mul,coeff_one,
    ite_eq_right hi]

variable [CharP K 37]
local notation "Φ" => frobenius K 37

private theorem unit (a : K) : (L a).map Φ ≠ 0 :=
  (Polynomial.map_ne_zero_iff (frobenius K 37).injective).mpr (Good.linear_ne _)

private theorem no_unit (ha : a ≠ 0) (he : (L a).map Φ = 1) : False := by
  have hh := congrArg (fun f => coeff f 1) he
  simp [Good.linear,ha] at hh

theorem middle_two (ha : a ≠ 0) (h : Special (L a^2) (L a^3) (L a^6)) : False := by
  have hz : L (0:K) = 1 := by simp [Good.linear]
  have hh := h.test 0 (by rw [hz]; ring)
  rw [hz,Polynomial.map_one,one_pow,mul_one,show 3-1 = 2 by rfl,
    show (L a^2)^2*(L a^3)^34 = L a^32*(L a^2)^37 by ring,
    Good.contract_mul_power (by decide),small _ (by decide),one_mul,
    Polynomial.map_pow,Polynomial.map_pow] at hh
  apply no_unit ha
  apply mul_left_cancel₀ (pow_ne_zero 2 (unit a))
  linear_combination -hh

theorem middle_fourteen (ha : a ≠ 0) (h : Special (L a^14) (L a^21) (L a^5)) : False := by
  have hh := h.test a (by ring)
  rw [show 3-1 = 2 by rfl,
    show (L a^14)^2*(L a^21)^34 = L a^2*(L a^20)^37 by ring,
    Good.contract_mul_power (by decide),small _ (by decide),one_mul,
    Polynomial.map_pow,Polynomial.map_pow] at hh
  apply no_unit ha
  apply mul_left_cancel₀ (pow_ne_zero 21 (unit a))
  linear_combination hh

theorem positive (h : Special (L a^13*L b^2) (L a*L b^3) (L a^2*L b^6)) :
    (L a^23*L b^32).coeff 37 = b^37 := by
  have hz : L (0:K) = 1 := by simp [Good.linear]
  have hh := h.test 0 (by rw [hz]; ring)
  rw [hz,Polynomial.map_one,one_pow,mul_one,show 3-1 = 2 by rfl,
    show (L a^13*L b^2)^2*(L a*L b^3)^34 =
      L a^23*L b^32*(L a*L b^2)^37 by ring,
    Good.contract_mul_power (by decide)] at hh
  simp only [Polynomial.map_mul,Polynomial.map_pow] at hh
  have he : contract 37 (L a^23*L b^32) = (L b).map Φ := by
    apply mul_right_cancel₀ (mul_ne_zero (unit a) (pow_ne_zero 2 (unit b)))
    linear_combination hh
  have ht := congrArg (fun f => coeff f 1) he
  rw [coeff_contract (by decide),one_mul,coeff_map] at ht
  simpa [Good.linear,frobenius_def,coeff_one] using ht

theorem mixed (h : Special (L a^13*L b) (L a*L b^20) (L a^2*L b^3)) :
    (L a^23*L b^16).coeff 37 = 0 := by
  have hh := h.test b (by ring)
  rw [show 3-1 = 2 by rfl,
    show (L a^13*L b)^2*(L a*L b^20)^34 =
      L a^23*L b^16*(L a*L b^18)^37 by ring,
    Good.contract_mul_power (by decide)] at hh
  simp only [Polynomial.map_mul,Polynomial.map_pow] at hh
  have he : contract 37 (L a^23*L b^16) = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero (unit a) (pow_ne_zero 20 (unit b)))
    linear_combination hh
  have ht := congrArg (fun f => coeff f 1) he
  rwa [coeff_contract (by decide),one_mul,coeff_one,ite_eq_right (by decide : 1 ≠ (0:ℕ))] at ht

end J2.Fifteen37
