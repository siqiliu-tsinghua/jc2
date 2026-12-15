module

public import J2.TwoTwentyEight.Input
public import J2.Moment.TiltReflection

/-! # Reading the resonant mean in the three leading columns -/

@[expose] public section
noncomputable section
namespace J2.MovingSeven
open Polynomial Residue Moment TwoTwentyEight

variable {K : Type*} [Field K] {P Q Z : Plane K} {J z : K}
  {p f M D E N W : Polynomial K}

theorem inverse (hw : W.coeff 0 = 1) : X^5 ∣ W^3*inverseCube W-1 := by
  have hd : X ∣ 1-W := X_dvd_iff.mpr (by rw [coeff_sub,coeff_one_zero,hw,sub_self])
  apply (pow_dvd_pow_of_dvd hd 5).trans
  refine ⟨-21+35*(1-W)-15*(1-W)^2,?_⟩
  unfold inverseCube
  ring

theorem cubic (hw : W.coeff 0 = 1) (hh : X^5 ∣ D+8*p*W) (hp : (p^3).coeff 4 = 0) :
    (D^3 * inverseCube W).coeff 4 = 0 := by
  have hh' : X^5 ∣ D-(-8*p*W) := by convert hh using 1; ring
  have hj := hh'.trans (sub_dvd_pow_sub_pow _ _ 3)
  have ht : X^5 ∣ D^3*inverseCube W-C ((-8:K)^3)*p^3 := by
    rw [map_pow,map_neg,map_ofNat]
    convert dvd_add (dvd_mul_of_dvd_left hj (inverseCube W))
      (dvd_mul_of_dvd_right (inverse hw) ((-8)^3*p^3)) using 1
    ring
  have hv := X_pow_dvd_iff.mp ht 4 (by decide)
  rwa [coeff_sub,coeff_C_mul,hp,mul_zero,sub_zero] at hv

theorem reflect_one {n : ℕ} (hm : W.Monic) (hd : W.natDegree = n) :
    (reflect n W).coeff 0 = 1 := by
  rw [coeff_reflect,revAt_le (Nat.zero_le _),tsub_zero,← hd,hm.coeff_natDegree]

theorem read_cube (hp : Trapezoid P 1 8 32) (r : Rows P M D E) (hm : Mother f M)
    (hf : border P = f^2) (hd : D.natDegree ≤ 7)
    (hw : Light.Deep 5 40 (translateY p (Moment.tilt 1 8 32 P))) (hz : (p^3).coeff 4 = 0) :
    meanTerm M D = 0 := by
  have hh := (Light.variance (r := 8) (a := 5) (tilt_height 1 8 32 P) (by decide) hw).1
  have hA : (span K^12*M).natDegree = 26 := by
    rw [natDegree_mul (pow_ne_zero _ span_monic.ne_zero) hm.monic.ne_zero,
      natDegree_pow,span_degree,hm.degree]
  have hB : (span K^2*M).natDegree = 6 := by
    rw [natDegree_mul (pow_ne_zero _ span_monic.ne_zero) hm.monic.ne_zero,
      natDegree_pow,span_degree,hm.degree]
  have hu := reflect_one ((span_monic.pow 12).mul hm.monic) hA
  have hv := reflect_one ((span_monic.pow 2).mul hm.monic) hB
  have hc : IsCoprime X (reflect 26 (span K^12*M)) := by
    rw [coeff_zero_eq_eval_zero] at hu
    simpa using coprime_linear (z := (0:K)) (hu.trans_ne one_ne_zero)
  have h₀ := hp.reflection (Nat.zero_le 8)
  rw [tsub_zero,mul_zero,add_zero,coeffX_zero,hf,hm.factor,
    show (span K^7*M)^2 = (span K^12*M)*(span K^2*M) by ring,
    reflect_mul _ _ hA.le hB.le] at h₀
  rw [hp.reflection (by decide : 1 ≤ 8),r.first,reflect_mul _ _ hA.le hd,h₀] at hh
  apply cubic hv _ hz
  apply hc.pow_left.dvd_of_dvd_mul_left
  convert hh using 1
  push_cast
  ring

end J2.MovingSeven
