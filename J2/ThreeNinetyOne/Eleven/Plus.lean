module

public import J2.ThreeNinetyOne.Eleven.Quadratic

/-! # The last coefficient in the positive forty-nine case -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good

variable {K : Type*} [Field K] [CharP K 7]
    {f g l t u v : K[X]} {a b c : K} {i j : ℕ}

theorem top_three (a : K) (ht : t.coeff 0 = 1) (hd : t.natDegree ≤ 2)
    (h₁ : t.coeff 1 = 4*a) (h₂ : t.coeff 2 = 2*a^2) (hg : g = linear a^4*t^5) :
    g.coeff 12 = 4*a^12 ∧ g.coeff 13 = 0 ∧ g.coeff 14 = 4*a^14 := by
  have hr : g = 1 + 24*(C a*X)^1 + 256*(C a*X)^2 +
        1604*(C a*X)^3 + 6581*(C a*X)^4 + 18684*(C a*X)^5 +
        37866*(C a*X)^6 + 55744*(C a*X)^7 + 60056*(C a*X)^8 +
        47264*(C a*X)^9 + 26832*(C a*X)^10 + 10688*(C a*X)^11 +
        2832*(C a*X)^12 + 448*(C a*X)^13 + 32*(C a*X)^14 := by
    rw [hg,expand_quad ht hd,h₁,h₂,linear,map_mul,map_mul,map_ofNat,map_ofNat,map_pow]
    ring
  rw [hr]
  norm_num [coeff_add,coeff_ofNat_mul,mul_pow,← map_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_one]
  have hz : (7:K) = 0 := CharP.cast_eq_zero K 7
  refine ⟨?_,?_,?_⟩
  · left; linear_combination 404*hz
  · left; linear_combination 64*hz
  · left; linear_combination 4*hz

theorem top_contract (hg : g.coeff 0 = 1) (hd : g.natDegree ≤ 14)
    (h₁ : g.coeff 12 = 4*a^12) (h₂ : g.coeff 13 = 0) (h₃ : g.coeff 14 = 4*a^14) :
    (contract 49 (g^8)).coeff 2 = 20*a^98 := by
  have hd' : (contract 7 g).natDegree ≤ 2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_contract (by decide)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hg' : (contract 7 g).coeff 0 = 1 := by
    rw [coeff_contract (by decide),zero_mul,hg]
  have he : (contract 49 (g^8)).coeff 2 =
      (contract 7 (g*g^7)).coeff 14 := by
    rw [coeff_contract (by decide),coeff_contract (by decide),← pow_succ']
  rw [he,Good.contract_mul_power (by decide : 7 ≠ 0),expand_quad hg' hd']
  simp only [add_mul,one_mul,coeff_add,mul_assoc,coeff_C_mul,coeff_X_mul,coeff_X_pow_mul']
  norm_num [coeff_map,coeff_contract (by decide : 7 ≠ 0),h₁,h₂,h₃,map_mul,map_ofNat,map_pow (frobenius K 7),frobenius_def]
  ring

theorem plus (ha : a ≠ 0) (ht : t.coeff 0 = 1) (hd : t.natDegree ≤ 2)
    (h : Model (linear a^13*t^4) (linear a^4*t^5) l) (hm : Missing (linear a^40*t)) :
    False := by
  obtain ⟨h₁,h₂⟩ := quadratic ha ht hd hm
  obtain ⟨h₃,h₄,h₅⟩ := top_three a ht hd h₁ h₂ rfl
  have hd' : (linear a^4*t^5).natDegree ≤ 14 := by
    apply natDegree_mul_le.trans
    have := lin_degree a 4
    rw [natDegree_pow t]
    omega
  have he := top_contract h.g0 hd' h₃ h₄ h₅
  rw [show (linear a^4*t^5)^8 = linear a^32*t^40 by ring,plus_relation ha ht h,
    twist,coeff_map,h₂,map_mul,map_ofNat,map_pow,iterateFrobenius_def] at he
  have hz : (7:K) = 0 := CharP.cast_eq_zero K 7
  apply mul_ne_zero (Good.natCast_nonzero (by decide : 0 < 4) (by decide : 4 < 7) (K := K))
    (pow_ne_zero 98 ha)
  change 4*a^98 = 0
  linear_combination -he - 2*a^98*hz

/-- Taking the thirty-seventh power inverts the fourth power on eight-jets in
characteristic seven. The two coefficients cannot both vanish. -/
theorem Model.detect [IsAlgClosed K] (h : Model f g l) (hm : Missing (f^37)) : False := by
  cases h.shape with
  | plus a t ha ht hd hf hg =>
    subst f g
    apply plus ha ht hd h
    exact hm.low (unit_origin_mul (unit_origin_pow (linear_zero a) 9) (unit_origin_pow ht 3))
      (by ring)
  | minus a t ha ht hd hf hg =>
    subst f
    apply minus ha ht hd
    exact hm.low (unit_origin_mul (unit_origin_pow (linear_zero a) 2) (unit_origin_pow ht 3))
      (by ring)
  | both a b t ha hb hn ht hd hf hg =>
    subst f
    apply Eleven.mixed hn ht hd
    exact hm.low (unit_origin_mul (unit_origin_mul (unit_origin_pow (linear_zero a) 9)
      (unit_origin_pow (linear_zero b) 2)) (unit_origin_pow ht 3)) (by ring)
  | doublePlus a ha hf =>
    subst f
    apply miss_power (j := 30) (m := 2) (n := 4) ha (by decide) (by decide) (by decide) rfl
    exact hm.low (unit_origin_pow (linear_zero a) 16) (by ring)
  | doubleMinus a ha hf =>
    subst f
    apply miss_power (j := 25) (m := 4) (n := 3) ha (by decide) (by decide) (by decide) rfl
    exact hm.low (unit_origin_pow (linear_zero a) 1) (by ring)

end J2.ThreeNinetyOne.Eleven
