module

public import J2.ThreeNinetyOne.Eleven.NoMixed

/-! # The remaining simple root in the negative forty-nine case -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

variable {K : Type*} [Field K]
    {A B R S : K[X]} {β J δ z a b c d u v : K}
    {f g h r l t p q : Polynomial K} {n i j m k e : ℕ}

variable {s w T M : K[X]} {α γ ρ ξ : K}


variable [CharP K 7]

theorem Model.contact_contract (h : Model f g l) (ha : a ≠ 0)
    (hf : f = L a^3*(L a*L b)^4) (hg : g = L a^16*(L a*L b)^5) :
    contract 49 (L a^21*L b^40) = twist (L b) := by
  have hz : L (0:K) = 1 := by simp [linear]
  have hq := Mixed.contract_pair (unit_origin_mul (linear_zero a) (linear_zero b))
    h (Ne.symm ha) (by rw [hz,one_pow,one_mul,hf]) (by rw [hz,one_pow,one_mul,hg])
  rw [hz,one_pow,one_mul,
    show L a^30*(L a*L b)^40 = (L a^21*L b^40)*L a^49 by ring,contract_power,
    show L a*L b = L b*L a by ring] at hq
  simp only [twist,Polynomial.map_mul] at hq
  exact mul_right_cancel₀ (ne_zero (twist_zero (linear_zero a))) hq

theorem Model.contact_parameter (h : Model f g l) (ha : a ≠ 0)
    (hf : f = L a^3*(L a*L b)^4) (hg : g = L a^16*(L a*L b)^5) :
    b = 0 ∨ b = a ∨ b = -2*a := by
  have hc : contract 7 (L b^5) = 1 := by
    ext i
    rw [coeff_contract (by decide),coeff_one]
    split
    next hi => rw [hi,zero_mul,unit_origin_pow (linear_zero b) 5]
    exact coeff_eq_zero_of_natDegree_lt ((lin_degree _ _).trans_lt (by omega))
  have he : (contract 7 (L b^5*(L a^3*L b^5)^7)).coeff 7 = b^49 := by
    have hv := congrArg (fun q : K[X] => q.coeff 1) (h.contact_contract ha hf hg)
    rw [coeff_contract (by decide),twist,coeff_map,show (L b).coeff 1 = b by simp [linear,coeff_one],
      iterateFrobenius_def] at hv
    rw [coeff_contract (by decide),
      show L b^5*(L a^3*L b^5)^7 = L a^21*L b^40 by ring]
    exact hv
  rw [Good.contract_mul_power (by decide : 7 ≠ 0),hc,one_mul,coeff_map,frobenius_def] at he
  have hx : (L a^3*L b^5).coeff 7 = b^7 :=
    (frobenius K 7).injective (by change _^7 = (b^7)^7; rw [he,← pow_mul])
  have hh : b^4*(b-a)^2*(b+2*a) = 0 := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (L a^3).coeff i*(L b^5).coeff j)] at hx
    norm_num [Finset.sum_range_succ,lin_coeff,Nat.choose] at hx
    have h₇ : (7:K) = 0 := CharP.cast_eq_zero K 7
    linear_combination -hx + a^3*b^4*h₇
  rcases mul_eq_zero.mp hh with he|he
  · rcases mul_eq_zero.mp he with he|he
    · exact Or.inl (eq_zero_of_pow_eq_zero he)
    exact Or.inr (Or.inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)))
  exact Or.inr (Or.inr (by linear_combination he))

end J2.ThreeNinetyOne.Eleven
