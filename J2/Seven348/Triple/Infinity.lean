module

public import J2.Seven348.Triple.Interpolation

/-! # The Laurent polynomial part of the homogeneous solution at infinity -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {T M G U B D E : K[X]} {z y g h k u w i j a b c d ε : K}

open GD

def headPart (T M : K[X]) := (T^12*M^9) /ₘ X^51

theorem head_le (ht : T.natDegree = 3) (hm : M.natDegree = 3) :
    (headPart T M).natDegree ≤ 12 := by
  rw [headPart,natDegree_divByMonic _ (monic_X_pow _),natDegree_X_pow]
  have hh := natDegree_mul_le (p := T^12) (q := M^9)
  rw [natDegree_pow,natDegree_pow,ht,hm] at hh
  omega

theorem tail_le (T M : K[X]) : ((T^12*M^9)%ₘ X^51).natDegree ≤ 50 := by
  have hh := natDegree_modByMonic_lt (T^12*M^9) (monic_X_pow 51) (by
    intro h
    have := congrArg natDegree h
    rw [natDegree_X_pow,natDegree_one] at this; contradiction)
  rw [natDegree_X_pow] at hh
  omega

theorem head_coeff (ft : T.Monic) (fm : M.Monic)
    (ht : T.natDegree = 3) (hm : M.natDegree = 3) :
    (T*headPart T M).coeff 15 = 1 := by
  have hc := congrArg (fun V : K[X] => V.coeff 63) (modByMonic_add_div (T^12*M^9) (X^51))
  have he : (T^12*M^9).natDegree = 63 := by
    rw [natDegree_mul (ft.pow _).ne_zero (fm.pow _).ne_zero,natDegree_pow,natDegree_pow,ht,hm]
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt ((tail_le T M).trans_lt (by decide : 50 < 63)),
    zero_add,show 63 = 12+51 from rfl,coeff_X_pow_mul] at hc
  rw [coeff_mul_add_eq_of_natDegree_le ht.le (head_le ht hm),← ht,coeff_natDegree,
    ft.leadingCoeff,one_mul,headPart,hc,show 12+51 = 63 from rfl,← he,coeff_natDegree,((ft.pow 12).mul (fm.pow 9)).leadingCoeff]

theorem factor_sub (T M D E : K[X]) : twoFactor 2 9 1 T M (D-E) =
    twoFactor 2 9 1 T M D-twoFactor 2 9 1 T M E := by
  simp only [twoFactor,map_sub]; ring

theorem factor_le (ht : T.natDegree = 3) (hm : M.natDegree = 3)
    (hd : D.natDegree ≤ 50) : (twoFactor 2 9 1 T M (T*D)).natDegree ≤ 59 := by
  have h₁ := natDegree_derivative_le T
  have h₂ := natDegree_derivative_le M
  have h₃ := natDegree_derivative_le D
  rw [twoFactor,derivative_mul]
  norm_num
  compute_degree; omega

variable [CharP K 17]

theorem head_low (ht : T.natDegree = 3) (hm : M.natDegree = 3) :
    (twoFactor 2 9 1 T M (T*headPart T M)).natDegree ≤ 8 := by
  let L := (T^12*M^9)%ₘ X^51
  have hz : (17:K[X]) = 0 := by
    rw [← map_ofNat C (n := 17),show (17:K) = 0 from CharP.cast_eq_zero _ 17,map_zero]
  have hh : twoFactor 2 9 1 T M (T*(T^12*M^9)) = 0 := by
    rw [twoFactor,derivative_mul,derivative_mul,derivative_pow,derivative_pow]
    norm_num [map_ofNat]
    linear_combination T^13*M^9*(derivative T*M+T*derivative M)*hz
  have hx : derivative (X^51:K[X]) = 0 := by
    rw [derivative_pow,map_natCast]
    have hn : (↑(51:ℕ):K[X]) = 0 := by push_cast; linear_combination 3*hz
    rw [hn,zero_mul,zero_mul]
  have he : X^51*twoFactor 2 9 1 T M (T*headPart T M) = -twoFactor 2 9 1 T M (T*L) := by
    have ha : X^51*(T*headPart T M) = T*(T^12*M^9)-T*L := by
      rw [mul_left_comm,headPart,← mul_sub]
      exact congrArg (T*·) (eq_sub_iff_add_eq'.mpr (modByMonic_add_div ..))
    rw [← show twoFactor 2 9 1 T M (X^51*(T*headPart T M)) =
        X^51*twoFactor 2 9 1 T M (T*headPart T M) by
        rw [twoFactor,twoFactor,derivative_mul,hx]; ring,
      ha,factor_sub,hh,zero_sub]
  by_cases hv : twoFactor 2 9 1 T M (T*headPart T M) = 0
  · simp [hv]
  have hd := congrArg natDegree he
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hv,natDegree_X_pow,natDegree_neg] at hd
  have hn := factor_le ht hm (tail_le T M)
  unfold L at hd
  omega

theorem factor_drop (ft : T.Monic) (fm : M.Monic)
    (ht : T.natDegree = 3) (hm : M.natDegree = 3)
    (hd : D.natDegree < 15) (hl : (twoFactor 2 9 1 T M D).natDegree ≤ 8) :
    D.natDegree ≤ 3 := by
  by_contra! hn
  have h := twoFactor_top 2 9 1 T M D
  have hc := natDegree_mul_le (p := (X:K[X])) (q := twoFactor 2 9 1 T M D)
  rw [natDegree_X] at hc
  rw [coeff_eq_zero_of_natDegree_lt (by omega),ft.leadingCoeff,fm.leadingCoeff,ht,hm] at h
  have he := (mul_eq_zero.mp h.symm).resolve_right
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < D.natDegree)))
  have hz : (↑(2*D.natDegree:ℕ):K) = 30 := by
    push_cast at he ⊢
    linear_combination he
  have hp : (17:ℤ) ∣ (2*D.natDegree-30:ℤ) := by
    apply (CharP.intCast_eq_zero_iff K 17 _).mp
    push_cast at hz ⊢
    exact sub_eq_zero.mpr hz
  omega

end J2.Seven348.Triple
