module

public import J2.Seventeen.Last

/-! # The seventh square-root coefficient survives in characteristic zero -/

@[expose] public section
noncomputable section
namespace J2.Seventeen
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {f g s S M U Z : Polynomial K}

theorem clash {z v : K} (hs : S.eval 0 = 1) (hu : U.natDegree = 2) (hz : z ≠ 0)
    (ha : M^2-S*U = X^8*C z) (hb : U^2-6*M*C z = X^4*C v) :
    36*z^3 = v^2 := by
  by_contra h
  have hd : U ∣ X^8*C (36*z^3-v^2) := by
    refine ⟨U^3-2*U*X^4*C v-36*C z^2*S,?_⟩
    rw [map_sub,map_mul,map_ofNat,map_pow,map_pow]
    linear_combination -36*C z^2*ha-(U^2+6*M*C z-X^4*C v)*hb
  have hi : U ≠ 0 := by intro e; rw [e,natDegree_zero] at hu; omega
  have hn : U.eval 0 ≠ 0 := by
    intro e
    have ht : X^2 ∣ 6*C z*M := by
      rw [mul_right_comm,show 6*M*C z = U^2-X^4*C v by linear_combination -hb]
      exact dvd_sub (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])) _)
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 2 ≤ 4)) _)
    have hm := (xpow_cancel (f := 6*C z) (by norm_num [hz])).mp ht
    have hw : X^4 ∣ S*U := by
      rw [show S*U = M^2-X^8*C z by linear_combination -ha]
      refine dvd_sub ?_ (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide : 4 ≤ 8)) _)
      rw [show 4 = 2*2 by decide,pow_mul]
      exact pow_dvd_pow_of_dvd hm _
    have hg := natDegree_le_of_dvd ((xpow_cancel (by rw [hs]; exact one_ne_zero)).mp hw) hi
    rw [natDegree_X_pow,hu] at hg
    omega
  obtain ⟨W,hW⟩ := hd
  have hw : W ≠ 0 := by
    intro e
    rw [e,mul_zero] at hW
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (C_ne_zero.mpr (sub_ne_zero.mpr h)) hW
  have hl := natDegree_le_of_dvd ((xpow_cancel (q := 8) hn).mp
    (show X^8 ∣ U*W by rw [← hW]; exact dvd_mul_right _ _)) hw
  have hr := congrArg natDegree hW
  rw [natDegree_X_pow] at hl
  rw [natDegree_mul_C (sub_ne_zero.mpr h),natDegree_X_pow,natDegree_mul hi hw,hu] at hr
  omega

theorem Pair.seventh (p : Pair f g) (h : Jet 1 2 8 f s) : s.coeff 7 ≠ 0 := by
  intro he
  obtain ⟨S,M,U,Z,t,r⟩ := p.cut h (by decide) (by decide) he
  have hs := p.sixth (r.lower (by decide))
  obtain ⟨ha,hb,hc⟩ := t.leading p
  obtain ⟨v,hv,hw⟩ := t.last
  have hd : U.natDegree = 2 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero (by have := t.tail; omega) ?_
    intro e
    rw [e,mul_zero] at hb
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hs) hb.symm
  have hu : U.coeff 2 = 4/3*(S.coeff 6)^3 := by linear_combination hb/3
  have hz : Z.coeff 0 = -(S.coeff 6)^4/3 := by rw [hc,ha,hu]; ring
  have hf : v = -2/9*(S.coeff 6)^6 := by rw [hw,hz,ha,hu]; ring
  have hi : Z.coeff 0 ≠ 0 := by
    rw [hz]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hs)) (by norm_num)
  have hl := eq_C_of_natDegree_eq_zero (show Z.natDegree = 0 by have := t.error; omega)
  have hn := clash (v := v) (M := M) t.base hd hi (by rw [← hl]; exact t.third) (by rw [← hl]; exact hv)
  rw [hf,hz] at hn
  have he' : 112*(S.coeff 6)^12 = 0 := by linear_combination -81*hn
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hs) he'

end J2.Seventeen
