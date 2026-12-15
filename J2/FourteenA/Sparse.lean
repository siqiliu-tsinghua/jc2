module

public import J2.FourteenA.Linear
public import J2.Fourteen.Powers
public import J2.LogBlock.Window

/-! # The first derivative of the inverse on the ten-root factor -/

@[expose] public section
noncomputable section
namespace J2.FourteenA
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {R S : Type*} [CommRing R] [CommRing S] {f g w U V : R[X]} {a b c d : R} {i j n : ℕ}

theorem silent [CharP R 5] (h : derivative f = 0) (hi : ¬5 ∣ i) : f.coeff i = 0 := by
  have hu : IsUnit (i:ZMod 5) :=
    isUnit_iff_ne_zero.mpr (by rw [Ne,CharP.cast_eq_zero_iff _ 5]; exact hi)
  have hu' : IsUnit (i:R) := by simpa using hu.map (ZMod.castHom (dvd_refl 5) R)
  apply hu'.mul_left_cancel
  rw [← LogBlock.radial_coeff,h,mul_zero,coeff_zero,mul_zero]

theorem upper [CharP R 5] (hd : f.natDegree = 10) (hm : f.Monic) (he : derivative f = 0) :
    GD.Agree 5 (reflect 10 f) 1 := by
  apply GD.Agree.of_coeff
  intro i hi
  rw [coeff_reflect,revAt_le (by omega),coeff_one]
  by_cases hz : i = 0
  · rw [hz,Nat.sub_zero,← hd,hm.coeff_natDegree,ite_eq_left rfl]
  rw [ite_eq_right hz]
  exact silent he (by omega)

theorem fifth_law [CharP R 5] (he : GD.Agree 5 f 1) (ha : a^5 = 0) :
    GD.Agree 25 (((1+C a*X)*f)^5) 1 := by
  rw [mul_pow,add_pow_char _ _ 5,mul_pow,← map_pow,ha,map_zero,zero_mul,add_zero,one_pow,one_mul]
  rw [GD.Agree,← one_pow 5 (M := R[X]),← sub_pow_char,show 25 = 5*5 by decide,pow_mul]
  exact pow_dvd_pow_of_dvd he _

theorem silent_inverse [Nontrivial R] [CharP R 5] (hm : f.Monic) (hd : f.natDegree = 10)
    (he : derivative f = 0) (hv : V.natDegree ≤ 9)
    (hh : f ∣ V*(X*((X+C a)*X^14))-1) : derivative ((X+C a)*V) = 0 := by
  obtain ⟨D,hD⟩ := hh
  rw [show V*(X*((X+C a)*X^14)) = (X+C a)*V*X^15 by ring] at hD
  have hc : IsCoprime f (X^15) := by
    refine ⟨-D,(X+C a)*V,?_⟩
    linear_combination hD
  have hz : derivative (X^15:R[X]) = 0 := by
    rw [derivative_X_pow,show (↑(15:ℕ):R) = 0 from (CharP.cast_eq_zero_iff R 5 _).mpr
      (by decide),map_zero,zero_mul]
  have ht := congrArg derivative hD
  rw [map_sub,derivative_one,sub_zero,derivative_mul,hz,mul_zero,add_zero] at ht
  conv_rhs at ht => rw [derivative_mul,he,zero_mul,zero_add]
  by_contra hn
  apply hm.not_dvd_of_natDegree_lt hn _ (hc.dvd_of_dvd_mul_right ⟨_,ht⟩)
  have hu : ((X+C a)*V).natDegree ≤ 10 :=
    natDegree_mul_le.trans (by rw [natDegree_X_add_C];omega)
  have hs := natDegree_derivative_le ((X+C a)*V)
  omega

end J2.FourteenA
