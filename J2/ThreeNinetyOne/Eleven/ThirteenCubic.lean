module

public import J2.ThreeNinetyOne.Eleven.ThirteenOrder

/-! # Rigidity of the monic polynomial with a gap in its cube -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

namespace Fold

def profile (a : K) := X^7*(X^2-C a)^3

theorem profile_eq (a : K) :
    profile a = X^13 - C (3*a)*X^11 + C (3*a^2)*X^9 - C (a^3)*X^7 := by
  simp only [profile,map_mul,map_pow,map_ofNat]
  ring

variable [CharP K 7]

theorem profile_cube (a : K) :
    profile a^3 = X^39 - C (2*a)*X^37 + C (a^2)*X^35 -
      C (a^7)*X^25 + C (2*a^8)*X^23 - C (a^9)*X^21 := by
  rw [profile,mul_pow,← pow_mul (X^2-C a),show 3*3 = 7+2 from rfl,pow_add,
    sub_pow_char _ _ (p:=7)]
  simp only [map_mul,map_pow,map_ofNat]
  ring

theorem same (df : f.natDegree ≤ 13) (dg : g.natDegree ≤ 13)
    (hf : f.coeff 13 = 1) (hg : g.coeff 13 = 1)
    (ht : ∀ i, 9 ≤ i → i ≤ 13 → f.coeff i = g.coeff i)
    (hc : ∀ i, 26 ≤ i → i < 35 → (f^3).coeff i = (g^3).coeff i) : f = g := by
  have dl : (f-g).natDegree ≤ 8 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub]
    by_cases hi' : i ≤ 13
    · rw [ht i hi hi',sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (df.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (dg.trans_lt (by omega)),sub_self]
  let p := f*f + f*g + g*g
  have dp : p.natDegree = 26 := by
    have dm {r s : K[X]} (hr : r.natDegree ≤ 13) (hs : s.natDegree ≤ 13) :
        (r*s).natDegree ≤ 26 :=
      natDegree_mul_le.trans (Nat.add_le_add hr hs)
    refine le_antisymm ((natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (dm df df) (dm df dg))) (dm dg dg)))
      (le_natDegree_of_ne_zero ?_)
    rw [show p = _ from rfl,coeff_add,coeff_add,show 26 = 13+13 from rfl,
      coeff_mul_add_eq_of_natDegree_le df df,coeff_mul_add_eq_of_natDegree_le df dg,
      coeff_mul_add_eq_of_natDegree_le dg dg,hf,hg]
    norm_num
    exact char_ne 3 (by decide)
  have he : (f-g)*p = f^3-g^3 := by unfold p; ring
  have dc : ((f-g)*p).natDegree ≤ 25 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases hj : i < 35
    · rw [he,coeff_sub,hc i hi hj,sub_self]
    exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (by omega))
  by_contra hn
  have hp : p ≠ 0 := by intro hz; simp [hz] at dp
  rw [natDegree_mul (sub_ne_zero.mpr hn) hp,dp] at dc
  omega

/-- Comparison with the binomial profile fixes the last possible
coefficient before the second gap. -/
theorem pure (df : f.natDegree ≤ 13) (hf : f.coeff 13 = 1)
    (h₁ : f.coeff 12 = 0) (h₂ : f.coeff 11 = 4*a)
    (h₃ : f.coeff 10 = 0) (h₄ : f.coeff 9 = 3*a^2)
    (hc : ∀ i, 26 ≤ i → i < 35 → (f^3).coeff i = 0) (h₇ : (f^3).coeff 25 = a^7) :
    a = 0 ∧ f = X^13 := by
  have hn : (7:K) = 0 := CharP.cast_eq_zero K 7
  have he : f = profile a := by
    apply same df _ hf
    · rw [profile_eq]
      simp only [coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_X_pow]
      norm_num
    · intro i hi hu
      rw [profile_eq]
      simp only [coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_X_pow]
      interval_cases i <;> norm_num [hf,h₁,h₂,h₃,h₄]
      linear_combination a*hn
    · intro i hi hu
      rw [hc i hi hu,profile_cube]
      simp only [coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_X_pow]
      split_ifs <;> first | omega | ring
    rw [profile_eq]
    compute_degree!
  rw [he,profile_cube] at h₇
  simp only [coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_X_pow] at h₇
  norm_num at h₇
  have hz : 2*a^7 = 0 := by linear_combination -h₇
  have ha := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (char_ne 2 (by decide)))
  exact ⟨ha,by rw [he,ha,profile]; simp; ring⟩

end Fold

end Thirteen

end J2.ThreeNinetyOne.Eleven
