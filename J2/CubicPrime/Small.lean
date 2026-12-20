module

public import J2.CubicPrime.PairTest

/-! # The fourth and fifth coefficients at the tenfold point -/

@[expose] public section
noncomputable section
namespace J2.CubicPrime
open Polynomial Good

variable {K : Type*} [Field K] {f g l H A B : K[X]} {a b c d : K}
    {p m n w i j u v : ℕ}

local notation "L" => Good.linear

theorem row23 [CharP K 23] [IsAlgClosed K] (h : Small f g l) (hu : GD.Agree 23 (H*f) g)
    (hi : i = 4 ∨ i = 5) : H.coeff i ≠ 0 := by
  obtain ⟨a,b,T,hab,hT,hf,hg,ht⟩ := small h
  intro hz
  rw [coeff_quotient h.f0 hu (V := L a^18*L b^8*T) (by
    rw [hf,hg]
    convert frob_mul (p := 23) a (L a^3*L b^9*T^4) using 1
    ring) (by omega : i < 23)] at hz
  have hc := contract_one ht
  by_cases ha : a = 0
  · subst a
    have hb := Ne.symm hab
    have hd := h.dg
    rw [hg,show L (0 : K) = 1 by simp [Good.linear],one_pow,one_mul,
      natDegree_mul (pow_ne_zero _ (linear_ne _)) (pow_ne_zero _ (Good.ne_zero hT)),
      natDegree_pow,natDegree_pow,degree_linear hb] at hd
    have hh := linear_form hT (by omega)
    rw [show L (0 : K) = 1 by simp [Good.linear],one_pow,one_mul] at hc hz
    rw [hh] at hz
    rw [show T^16 = L (T.coeff 1)^16 by rw [← hh]] at hc
    have he : (L b^13*L (T.coeff 1)^16).coeff 23 =
        if (1:ℕ) = 1 then (T.coeff 1)^23 else 0 := hc
    rw [← pow_one (L (T.coeff 1))] at hz
    rcases hi with rfl|rfl
    · exact hb (vanish_binary he hz bin23_13_4)
    exact hb (vanish_binary he hz bin23_13_5)
  have hd := h.df
  rw [hf,← pow_one (L b)] at hd
  have hd' := residual_degree ha hT hd
  have hh : T = 1 := (eq_C_of_natDegree_eq_zero (show T.natDegree = 0 by omega)).trans
    (by rw [hT,map_one])
  rw [hh,one_pow,mul_one,coeff_one,ite_eq_right (by decide : (1:ℕ) ≠ 0),zero_pow
    (by decide : 23 ≠ 0)] at hc
  rw [hh,mul_one] at hz
  have he : (L a^12*L b^13).coeff 23 = if (8:ℕ) = 1 then b^23 else 0 := hc
  rcases hi with rfl|rfl
  · exact ha (vanish_binary he hz bin23_12_4)
  exact ha (vanish_binary he hz bin23_12_5)

theorem no_first [CharP K 37] (hb : b ≠ 0) (hH : H.coeff 0 = 1)
    (hd : (L b^15*H^4).natDegree ≤ 21)
    (ht : (L b^20*H^30).coeff 37 = (H.coeff 1)^37)
    (hi : i = 6 ∨ i = 7) (hz : (L b^13*H).coeff i = 0) : False := by
  rw [natDegree_mul (pow_ne_zero _ (linear_ne _)) (pow_ne_zero _ (Good.ne_zero hH)),
    natDegree_pow,natDegree_pow,degree_linear hb] at hd
  have hh := linear_form hH (by omega)
  rw [hh,← pow_one (L (H.coeff 1))] at hz
  have he : (L b^20*L (H.coeff 1)^30).coeff 37 =
      if (1:ℕ) = 1 then (H.coeff 1)^37 else 0 := by rwa [← hh]
  rcases hi with rfl|rfl
  · exact hb (vanish_binary he hz bin37_20_6)
  exact hb (vanish_binary he hz bin37_20_7)

end J2.CubicPrime
