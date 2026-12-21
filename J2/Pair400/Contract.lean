module

public import J2.TwoTwenty.Mixed

/-! # 两处九重角在特征 31 的六次约束 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

local notation "L" => Good.linear
local notation "Φ" => frobenius K 31

theorem turn_linear (a b : K) : Good.dilate a (L b) = L (b*a) := by
  simp [Good.linear,mul_assoc]

def tenTest (t : K) := t^6 + 12*t^5 + 16*t^4 + 23*t^3 + t^2 + 28*t + 7
def twoTest (t : K) := t^6 + 10*t^5 + 24*t^4 + 3*t^3 + 2*t^2 + 18*t + 14

variable [CharP K 31]

theorem ten_contract (h : Special (L a^10*L b^3) (L a^3*L b^4) (L a^9*L b^12)) :
    contract 31 (L a^18*L b^24) = (L b).map Φ := by
  have hz : L (0:K) = 1 := by simp [Good.linear]
  have hh := h.test 0 (by rw [hz]; ring)
  rw [hz,Polynomial.map_one,one_pow,mul_one,show (L a^10*L b^3)^3*(L a^3*L b^4)^27 =
    L a^18*L b^24*(L a^3*L b^3)^31 by ring,Good.contract_mul_power (by decide)] at hh
  simp only [Polynomial.map_pow,Polynomial.map_mul] at hh
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3
    (show (L a).map Φ ≠ 0 by rw [frob_linear]; exact Good.linear_ne _))
    (pow_ne_zero 3 (show (L b).map Φ ≠ 0 by rw [frob_linear]; exact Good.linear_ne _)))
  linear_combination hh

theorem two_contract (h : Special (L a^2*L b^3) (L a^13*L b^4) (L a^8*L b^12)) :
    contract 31 (L a^16*L b^24) = (L b).map Φ := by
  have hh := h.test a (by ring)
  rw [show (L a^2*L b^3)^3*(L a^13*L b^4)^27 =
    L a^16*L b^24*(L a^11*L b^3)^31 by ring,Good.contract_mul_power (by decide)] at hh
  simp only [Polynomial.map_pow,Polynomial.map_mul] at hh
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 13
    (show (L a).map Φ ≠ 0 by rw [frob_linear]; exact Good.linear_ne _))
    (pow_ne_zero 3 (show (L b).map Φ ≠ 0 by rw [frob_linear]; exact Good.linear_ne _)))
  linear_combination hh

theorem normalized (ha : a ≠ 0)
    (h : contract 31 (L a^n*L (t*a)^24) = (L (t*a)).map Φ) :
    (L 1^n*L t^24).coeff 31 = t^31 := by
  have hh := congrArg (fun p => coeff p 1) h
  rw [coeff_contract (by decide : 31 ≠ 0),one_mul,frob_linear,
    show L a^n*L (t*a)^24 = Good.dilate a (L 1^n*L t^24) by
      rw [map_mul,map_pow,map_pow,turn_linear,turn_linear,one_mul],Good.coeff_dilate] at hh
  apply mul_right_cancel₀ (pow_ne_zero 31 ha)
  rw [← mul_pow,hh,Good.linear,coeff_add,coeff_one,coeff_C_mul_X]
  simp

omit [CharP K 31] in
theorem contract_sum (t : K) (hn' : n ≤ 31) :
    (L 1^n*L t^24).coeff 31 =
      ∑ i ∈ Finset.Icc 7 n, (n.choose i : K)*(24:ℕ).choose (31-i)*t^(31-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (L (1:K)^n).coeff i*(L t^24).coeff j)]
  have ht : Finset.Icc 7 n ⊆ Finset.range (31+1) := by
    intro i hi
    simp only [Finset.mem_Icc,Finset.mem_range] at *
    omega
  rw [← Finset.sum_subset ht]
  · simp only [coeff_linear,one_pow,mul_one,mul_assoc]
  intro i _ hi
  rw [Finset.mem_Icc] at hi
  rw [coeff_linear,coeff_linear]
  rcases lt_or_ge n i with h|h
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul,zero_mul]
  rw [Nat.choose_eq_zero_of_lt (by omega : 24 < 31-i),Nat.cast_zero,zero_mul,mul_zero]

set_option maxHeartbeats 1200000 in
theorem ten_test (ha : a ≠ 0)
    (h : contract 31 (L a^18*L (t*a)^24) = (L (t*a)).map Φ) :
    t = 0 ∨ t = 1 ∨ tenTest t = 0 := by
  have he := normalized ha h
  rw [contract_sum t (by decide), show Finset.Icc 7 18 =
    ({7,8,9,10,11,12,13,14,15,16,17,18} : Finset ℕ) by decide] at he
  norm_num [Nat.choose] at he
  have hp : (31:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 31
  have hm : t^13*(t-1)^12*tenTest t = 0 := by
    unfold tenTest
    linear_combination (-2*t^29 + 13*t^28 - 44*t^27 + 102*t^26 - 193*t^25 + 1367*t^24 + 33308*t^23 +
        433708*t^22 + 2855985*t^21 + 10909355*t^20 + 25452416*t^19 + 37200902*t^18 +
        34163721*t^17 + 19359505*t^16 + 6453169*t^15 + 1138792*t^14 + 80521*t^13)*hp - he
  simpa [mul_eq_zero,sub_eq_zero,or_assoc] using hm

set_option maxHeartbeats 1200000 in
theorem two_test (ha : a ≠ 0)
    (h : contract 31 (L a^16*L (t*a)^24) = (L (t*a)).map Φ) :
    t = 0 ∨ t = 1 ∨ twoTest t = 0 := by
  have he := normalized ha h
  rw [contract_sum t (by decide), show Finset.Icc 7 16 =
    ({7,8,9,10,11,12,13,14,15,16} : Finset ℕ) by decide] at he
  norm_num [Nat.choose] at he
  have hp : (31:K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 31
  have hm : t^15*(t-1)^10*twoTest t = 0 := by
    unfold twoTest
    linear_combination (-t^29 + 3*t^28 + 2*t^27 - 29*t^26 + 74*t^25 + 272*t^24 + 10029*t^23 +
        101846*t^22 + 522827*t^21 + 1497235*t^20 + 2495424*t^19 + 2431383*t^18 +
        1339772*t^17 + 379594*t^16 + 42178*t^15)*hp - he
  simpa [mul_eq_zero,sub_eq_zero,or_assoc] using hm

end J2.Pair400
