module

public import J2.Poles.PairedValue
public import J2.GD.Positive.Normalize

/-! # A triple point and a simple satellite in the same column -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q : Plane K} {f : Polynomial K} {z a p v w J : K}
    {r k : ℕ}

/-- The highest coefficient fixes the scalar for *both* powers of a column. -/
theorem border_from_top (hf : f ≠ 0) (hd : f.natDegree = k) (hp : border P = C p*f^r)
    (ht : (border P).coeff (r*k) = a^r) :
    border P = (C a * GD.unitLeading f)^r := by
  have he : border P = C (p*f.leadingCoeff^r)*(GD.unitLeading f)^r := by
    rw [hp,map_mul,map_pow,mul_assoc,← mul_pow,GD.unitLeading,mul_left_comm (C f.leadingCoeff),
      ← map_mul,mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hf),map_one,mul_one]
  have hh := ((GD.unit_monic hf).pow r).coeff_natDegree
  rw [natDegree_pow,GD.unit_degree hf,hd] at hh
  rw [he,coeff_C_mul,hh,mul_one] at ht
  rw [he,ht,mul_pow,map_pow]

theorem last_linear (hf : f.Monic) (hd : f.natDegree = k+1) (hz : f.rootMultiplicity z = k) :
    ∃ b : K, z ≠ b ∧ f = (X-C z)^k*(X-C b) := by
  obtain ⟨g,hg,hn⟩ := order_factor hf.ne_zero z
  rw [hz] at hg
  have hm := (monic_X_sub_C z).pow k
  have gm := hm.of_mul_monic_left (show (_*g).Monic by rwa [← hg])
  rw [hg,hm.natDegree_mul gm,natDegree_pow,natDegree_X_sub_C] at hd
  have he : g = X-C (-g.coeff 0) := by
    rw [map_neg,sub_neg_eq_add,← gm.eq_X_add_C (by omega)]
  refine ⟨_,?_,hg.trans (congrArg (_ * ·) he)⟩
  rw [he] at hn
  simp only [eval_sub,eval_X,eval_C] at hn
  exact sub_ne_zero.mp hn

namespace OneNinetyTwo

variable [CharZero K] [IsAlgClosed K]

theorem satellite (hf : f.Monic) (hd : f.natDegree = 4) (hz : f.rootMultiplicity z = 3)
    (ha : a ≠ 0) (hp : border P = (C a*f)^3) (hq : border Q = (C a*f)^4)
    (hJ : J ≠ 0) (hj : localJac 12 16 P Q = MvPolynomial.C J*x K^25)
    (hv : AtIndex P Q 12 100 5 v) (hw : AtIndex Q (P^3) 16 100 20 w) :
    TwinLaw J v w := by
  obtain ⟨b,hb,he⟩ := last_linear hf hd hz
  have hg := mul_ne_zero (C_ne_zero.mpr ha) hf.ne_zero
  have ho : ((C a*f).comp (X+C z)).rootMultiplicity 0 = 3 := by
    rw [order_comp hg (by simp),eval_add,eval_X,eval_C,zero_add,rootMultiplicity_mul hg,
      rootMultiplicity_C,zero_add,hz]
  have hn := mt (comp_X_add_C_eq_zero_iff (t := z)).mp hg
  have hc : localJac 12 16 (center z P) (center z Q) = MvPolynomial.C J*x K^25 := by
    rw [center,localJac_subst_y,hj]; simp [y]
  have g : Chart (center z P) (center z Q) 3 4 4 3 3 := by
    refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,
      Double.Column.starts ?_ hn ho,Double.Column.starts ?_ hn ho,J,hJ,hc⟩
    · rw [border_center,hp,pow_comp]
    · rw [border_center,hq,pow_comp]
  have src : Source P Q 12 16 3 := ⟨J,hj⟩
  have hv' := hv.only (k := 9) (l := 3) (by decide) (by decide) (by decide)
    (pow_ne_zero 3 ha) hb (by rw [hp,he,mul_pow,mul_pow,← pow_mul,map_pow]) src.single
    (by decide) (by decide)
  have hw' := hw.only (k := 12) (l := 4) (by decide) (by decide) (by decide)
    (pow_ne_zero 4 ha) hb (by rw [hq,he,mul_pow,mul_pow,← pow_mul,map_pow]) (src.swap.power 3)
    (by decide) (by decide)
  rw [map_pow] at hw'
  exact paired_value g hp hq hc (i := 5) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide) (g := C a*(X-C b)) (by rw [he,mul_left_comm])
    (by simp [ha,sub_ne_zero.mpr hb]) hv' hw'

end OneNinetyTwo
end J2
