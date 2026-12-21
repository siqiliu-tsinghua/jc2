module

public import J2.ThreeNinetyOne.Eleven.BinaryLift
public import J2.ThreeNinetyOne.Eleven.ResponseReduce

/-! # The divided seventh-power derivative does not see the correction -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing
namespace DoubleMinus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r t B w : K[X]} {b p d j : K} {n i k l : ℕ}
  {F G H R T U W : Polynomial (ResidueField O)} {a c y : ResidueField O}


variable [CharP (ResidueField O) 7] [CharZero K]

omit [CharZero K] in
theorem add_seven (hB : RedPoly O B T) (hw : RedPoly O w W) :
    RedPoly O (B+7*w) T := by
  have hz : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  have hn : (7:Polynomial (ResidueField O)) = 0 := by
    rw [← map_ofNat C 7,hz,map_zero]
  simpa only [hn,zero_mul,add_zero] using hB.add ((RedPoly.ofNat O 7).mul hw)

theorem seven_mul : C (7:K)⁻¹*(7:K[X]) = 1 := by
  rw [← map_ofNat C 7,← map_mul,inv_mul_cancel₀ (by norm_num : (7:K) ≠ 0),map_one]

omit [CharP (ResidueField O) 7] in
theorem add_seven_delta (hw : RedPoly O w W) (B : K[X]) :
    RedPoly O (C (7:K)⁻¹*(B+7*w-B)) W := by
  rw [add_sub_cancel_left,← mul_assoc,seven_mul,one_mul]
  exact hw

theorem linearized (hB : RedPoly O B T) (hw : RedPoly O w W) :
    RedPoly O (C (7:K)⁻¹*((B+7*w)^6*GD.radial (B+7*w)-B^6*GD.radial B))
      (GD.radial (T^6*W)) := by
  have hv := add_seven hB hw
  have hp := red_scaled_pow hv hB (add_seven_delta hw B) 6
  have he := ((hv.pow 6).mul hw.radial).add (hp.mul hB.radial)
  rw [show C (7:K)⁻¹*((B+7*w)^6*GD.radial (B+7*w)-B^6*GD.radial B) =
    (B+7*w)^6*GD.radial w+C (7:K)⁻¹*((B+7*w)^6-B^6)*GD.radial B by
    have ha : GD.radial (B+7*w) = GD.radial B+7*GD.radial w := by
      simp [GD.radial,derivative_mul]; ring
    rw [ha]
    linear_combination (B+7*w)^6*GD.radial w*(seven_mul (K:=K))]
  rw [show GD.radial (T^6*W) = T^6*GD.radial W+
    ((6:ℕ):Polynomial (ResidueField O))*T^(6-1)*W*GD.radial T by
      rw [GD.radial,derivative_mul,derivative_pow,map_natCast]; unfold GD.radial; ring]
  exact he

theorem zero_change (hb : Red O b 1) (hB : RedPoly O B T)
    (hw : RedPoly O w W) (ht : Agree 49 (T^2) (L 1)) (hi : i < 49)
    (hg : (L b*(B+7*w)^5).coeff i = 0)
    (hz : Red O ((7:K)⁻¹*(L b*B^5).coeff i) 0) :
    Red O ((7:K)⁻¹*((B+7*w)^6*GD.radial (B+7*w)-B^6*GD.radial B).coeff i) 0 := by
  have hh := (red_line hb).mul (red_scaled_pow (add_seven hB hw) hB
    (add_seven_delta hw B) 5)
  have hu := hh.coeff i
  rw [show L b*(C (7:K)⁻¹*((B+7*w)^5-B^5)) =
        C (7:K)⁻¹*(L b*(B+7*w)^5-L b*B^5) by ring,
      coeff_C_mul,coeff_sub,hg,zero_sub,mul_neg] at hu
  have ha := hu.unique hz.neg
  rw [Nat.cast_ofNat] at ha
  rw [show L (1:ResidueField O)*((5:Polynomial (ResidueField O))*T^(5-1)*W) =
    C (5:ResidueField O)*(T^4*W*L 1) by rw [map_ofNat]; ring,coeff_C_mul,neg_zero] at ha
  have h₅ : (5:ResidueField O) ≠ 0 := by
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 7]; decide
  have hc : (T^6*W).coeff i = 0 := by
    rw [show T^6*W = T^4*W*T^2 by ring,((Agree.refl _).mul ht).coeff hi]
    exact (mul_eq_zero.mp ha).resolve_left h₅
  have hl := (linearized hB hw).coeff i
  rwa [coeff_C_mul,radial_coeff,hc,mul_zero] at hl

theorem compare_seventh (hb : Red O b 1) (hp : Red O p 0)
    (h₁₄ : Red O ((7:K)⁻¹*p^14) y)
    (hw : RedPoly O w W) (hg : (L b*(quad b p^37+7*w)^5).coeff i = 0)
    (hi : 39 ≤ i) (hi' : i ≤ 41) :
    Red O ((7:K)⁻¹*((quad b p^37+7*w)^6*GD.radial (quad b p^37+7*w)).coeff i)
      (amplitude i) := by
  let B := quad b p^37
  let A := L (1:ResidueField O)
  have ht : Agree 49 (((A^2)^37)^2) A := by
    have hs : Agree 49 (A^49) 1 := by
      rw [Agree,show A^49 = 1+C ((1:ResidueField O)^49)*X^49 from line_pow _,
        add_sub_cancel_left]
      exact dvd_mul_left _ _
    rw [← pow_mul,← pow_mul,show 2*37*2 = 1+49*3 by decide,pow_add,pow_one,pow_mul]
    simpa only [one_pow,mul_one] using (Agree.refl A).mul (hs.pow 3)
  have hc := zero_change hb ((red_quad hb hp).pow 37) hw ht (by omega : i < 49) hg
    (by rw [← pow_mul]; exact fifth_gap hb hp h₁₄ hi hi')
  have he : (i:K)*(quad b p^259).coeff i = 7*(B^6*GD.radial B).coeff i := by
    rw [← radial_coeff,show quad b p^259 = B^7 by unfold B; rw [← pow_mul],
      show GD.radial (B^7) = C (7:K)*(B^6*GD.radial B) by
        norm_num [GD.radial,derivative_pow]; ring,coeff_C_mul]
  have hh := seventh_gap hb hp hi hi'
  rw [mul_assoc,he,← mul_assoc,show (49:K)⁻¹*7 = (7:K)⁻¹ by norm_num] at hh
  rw [coeff_sub,mul_sub] at hc
  simpa only [B,sub_add_cancel,zero_add] using hc.add hh

end DoubleMinus

end J2.ThreeNinetyOne.Eleven
