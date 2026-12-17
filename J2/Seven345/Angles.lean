module

public import J2.SevenPair.Compare
import J2.Good.Polynomial
import J2.SevenPair.ReduceAngle
import J2.Seven345.Test

/-! # Comparing the two sevenfold ends in characteristic zero -/

@[expose] public section
noncomputable section
namespace J2.Seven345
open SevenPair SevenPair.Angle Check.Horner Good

variable {K : Type*} [Field K] [CharZero K] {x y r u : K}

theorem amp_ne (h : val x phi = 0) : amp x ≠ 0 := by
  obtain ⟨D,hD⟩ := over_prime K (by decide : Nat.Prime 71)
  obtain ⟨t,ht,hf⟩ := Reduction.at_angle D h
  exact div_ne_zero ((red ht _).ne (Test.amp_unit hf)) (by norm_num)

theorem drift_ne (h : val x phi = 0) : drift x ≠ 0 := by
  obtain ⟨A,hA⟩ := over_prime K (by decide : Nat.Prime 71)
  obtain ⟨t,ht,hf⟩ := Reduction.at_angle A h
  exact div_ne_zero ((red ht _).ne (Test.drift_unit hf)) (by norm_num)

theorem separated (hx : val x phi = 0) (hy : val y phi = 0)
    (he : eight x * amp y^2 = eight y * amp x^2) : x = y := by
  have he' : val x eightCoeffs*val y ampCoeffs^2 = val y eightCoeffs*val x ampCoeffs^2 := by
    unfold eight amp at he
    field_simp at he
    exact he
  obtain ⟨A,hA⟩ := over_prime K (by decide : Nat.Prime 71)
  obtain ⟨s,hs,hs'⟩ := Reduction.at_angle A hx
  obtain ⟨t,ht,ht'⟩ := Reduction.at_angle A hy
  have eq := ((red hs eightCoeffs).mul ((red ht ampCoeffs).pow 2)).eq
    ((red ht eightCoeffs).mul ((red hs ampCoeffs).pow 2)) he'
  rw [Test.second_eq hs',Test.second_eq ht',mul_assoc,mul_assoc,
    mul_comm (val t ampCoeffs ^ 2)] at eq
  have hv := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 (Test.amp_unit hs'))
    (pow_ne_zero 2 (Test.amp_unit ht'))) eq
  have hu : s = t := by rw [← Test.second_inverse hs',hv,Test.second_inverse ht']
  subst t
  exact lift_simple hs ht hx hy (Test.simple hs')

theorem no_opposite (hx : val x phi = 0) (hy : val y phi = 0)
    (he : Angle.source x*amp x^2*six y^5 + Angle.source y*amp y^2*six x^5 = 0) : False := by
  have he' : val x sourceCoeffs*val x ampCoeffs^2*val y sixCoeffs^5 +
      val y sourceCoeffs*val y ampCoeffs^2*val x sixCoeffs^5 = 0 := by
    unfold Angle.source amp six at he
    field_simp at he
    simpa only [mul_zero] using he
  obtain ⟨A,hA⟩ := over_prime K (by decide : Nat.Prime 71)
  obtain ⟨s,hs,hs'⟩ := Reduction.at_angle A hx
  obtain ⟨t,ht,ht'⟩ := Reduction.at_angle A hy
  have eq := ((((red hs sourceCoeffs).mul ((red hs ampCoeffs).pow 2)).mul
    ((red ht sixCoeffs).pow 5)).add (((red ht sourceCoeffs).mul
    ((red ht ampCoeffs).pow 2)).mul ((red hs sixCoeffs).pow 5))).of_eq_zero he'
  rw [Test.first_eq hs',Test.first_eq ht',mul_assoc,mul_assoc (val t Test.first),
    mul_comm (val t sixCoeffs ^ 5),← add_mul] at eq
  have hv := (mul_eq_zero.mp eq).resolve_right
    (mul_ne_zero (pow_ne_zero 5 (Test.six_unit hs')) (pow_ne_zero 5 (Test.six_unit ht')))
  apply Test.opposite (Test.first_root ht')
  rw [← eq_neg_of_add_eq_zero_left hv]
  exact Test.first_root hs'

theorem no_pole (hx : val x phi = 0) (hy : val y phi = 0)
    (hs : sameSource x y r u) (ha : amp x = r*u^2*amp y) (hp : pole x y r u = 0) : False := by
  apply no_opposite hx hy
  rw [hs,ha,eq_neg_of_add_eq_zero_left hp]
  ring

end J2.Seven345
