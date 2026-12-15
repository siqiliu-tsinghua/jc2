module

public import J2.FourteenC.Values

/-! # The initial bound on the linear term of the origin factor -/

@[expose] public section
noncomputable section
namespace J2.FourteenC
open Polynomial Fourteen

variable {R : Type*} [CommRing R] {w f g : R[X]} {a b c d e t z : R}

open GD
variable [CharP R 5]

theorem fifth (p : R[X]) (hp : p.coeff 0 = 1) : Agree 5 (p^5) 1 := by
  have hd : X ∣ p-1 := X_dvd_iff.mpr (by rw [coeff_sub,hp,coeff_one_zero,sub_self])
  rw [Agree,← show (p-1)^5 = p^5-1 by rw [sub_pow_char,one_pow]]
  exact pow_dvd_pow_of_dvd hd _

theorem initial (hs : Stem f g w)
    (hf : f = model a t b 0 0 0) (hb : b^2 = 0) :
    w.coeff 3 = 4*a^2*b := by
  have h₁ := ((fifth f hs.origins.1).pow 3).mul (.refl (f^4))
  rw [← pow_mul,← pow_add,one_pow,one_mul] at h₁
  have he : Agree 5 f ((1+C a*X)^3*(1+C b*X)) := by
    rw [hf,model,map_zero,zero_mul,zero_mul,zero_mul,add_zero,add_zero,add_zero]
    refine ⟨(1+C a*X)^3*(1+C b*X)*C t,?_⟩
    ring
  have h₂ := (((hs.powers5.1.lower (by decide : 5 ≤ 25)).trans h₁).trans (he.pow 4))
  rw [mul_pow,← pow_mul,show 3*4 = 5*2+2 by decide,pow_add,pow_mul (1+C a*X)] at h₂
  have h₃ := (((fifth (1+C a*X) (by simp)).pow 2).mul
    (.refl ((1+C a*X)^2))).mul (.refl ((1+C b*X)^4))
  rw [one_pow,one_mul] at h₃
  have h₄ : (1+C b*X)^4 = 1+4*C b*X := by
    have hz : (C b:R[X])^2 = 0 := by rw [← map_pow,hb,map_zero]
    linear_combination (6*X^2+4*C b*X^3+(C b)^2*X^4)*hz
  rw [(h₂.trans h₃).coeff (by decide : 3 < 5),h₄,
    show (1+C a*X)^2*(1+4*C b*X) =
      1+C (2*a+4*b)*X+C (a^2+8*a*b)*X^2+C (4*a^2*b)*X^3 by
        simp only [map_add,map_mul,map_pow,map_ofNat];ring]
  rw [coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
  norm_num [coeff_one]

end J2.FourteenC
