module

public import J2.TwoTwenty.Constant
public import J2.TwoTwenty.Shapes

/-! # The remaining three families and the cubic condition on the mixed family -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] [CharP K 31] {a b : K} {f g l : Polynomial K}

local notation "L" => Good.linear
local notation "Φ" => frobenius K 31

def cubic (a b : K) := 2*a^3+21*a^2*b+30*a*b^2+10*b^3

theorem Special.mixed_contraction (h : Special (L a^10*L b^2) (L a^3*L b^13)
    (L a^9*L b^8)) : contract 31 (L a^18*L b^16) = 1 := by
  have hh := h.test b (by ring)
  rw [show (L a^10*L b^2)^3*(L a^3*L b^13)^27 =
    L a^18*L b^16*(L a^3*L b^11)^31 by ring,Good.contract_mul_power (by decide)] at hh
  simp only [Polynomial.map_pow,Polynomial.map_mul] at hh
  have ha : (L a).map Φ ≠ 0 := by rw [frob_linear]; exact Good.linear_ne _
  have hb : (L b).map Φ ≠ 0 := by rw [frob_linear]; exact Good.linear_ne _
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 13 hb))
  linear_combination hh

theorem mixed_coeff (a b : K) :
    (L a^18*L b^16).coeff 31 = a^15*b^13*cubic a b := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (L a^18).coeff i*(L b^16).coeff j)]
  have ht : Finset.Icc 15 18 ⊆ Finset.range (31+1) := by decide
  rw [← Finset.sum_subset ht]
  · rw [show Finset.Icc 15 18 = ({15,16,17,18} : Finset ℕ) by decide]
    norm_num [coeff_linear,Nat.choose,cubic]
    have hp : (31:K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 31)
    linear_combination (a^15*b^13*(18*a^3+69*a^2*b+78*a*b^2+26*b^3))*hp
  · intro i _ hi
    rw [Finset.mem_Icc] at hi
    rw [coeff_linear,coeff_linear]
    rcases lt_or_ge 18 i with h|h
    · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul,zero_mul]
    rw [Nat.choose_eq_zero_of_lt (by omega : 16 < 31-i),Nat.cast_zero,zero_mul,mul_zero]

theorem Special.mixed (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Special (L a^10*L b^2) (L a^3*L b^13) (L a^9*L b^8)) : cubic a b = 0 := by
  have he := congrArg (fun p => coeff p 1) h.mixed_contraction
  simp only [coeff_contract (show 31 ≠ 0 by decide),one_mul,mixed_coeff,coeff_one,
    ite_eq_right (show 1 ≠ (0:ℕ) by decide)] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))

inductive Candidate : Polynomial K → Prop
  | ten (a b : K) (ha : a ≠ 0) : Candidate (L a^10*L b^3)
  | two (a b : K) (ha : a ≠ 0) : Candidate (L a^2*L b^3)
  | mixed (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hc : cubic a b = 0) :
      Candidate (L a^10*L b^2)

theorem Special.candidates [IsAlgClosed K] (h : Special f g l) : Candidate f := by
  cases h.shape with
  | small a ha => exact (h.small ha).elim
  | large a b ha => exact (h.large ha).elim
  | ten a b ha => exact .ten a b ha
  | two a b ha => exact .two a b ha
  | mixed a b ha hb hab => exact .mixed a b ha hb hab (h.mixed ha hb)

end J2.TwoTwenty
