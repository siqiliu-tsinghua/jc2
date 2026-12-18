module

public import J2.Twenty345.Twins.Six
public import J2.Twenty345.Affine

/-! # Move the two centres to one and minus one -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Twins
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Pivot

variable {F : Type*} [Field F] [CharP F 5] {G : Polynomial F} {z w : F}

theorem Six.move (h : Six G z w) : ∃ H : Polynomial F, Six H 1 (-1) := by
  let d := 3*(z-w)
  let a := 3*(z+w)
  have hn := h.ne
  have hd : d ≠ 0 := by unfold d; grind only
  have hz : d*1+a = z := by unfold d a; grind only
  have hw : d*(-1)+a = w := by unfold d a; grind only
  obtain ⟨H,f,ht,hg⟩ := rescale a hd h.degree.le
  have he : H.natDegree = 6 := ht.trans h.degree
  have hm : H.Monic := by
    rw [Monic,← coeff_natDegree,he,hg,← h.degree,coeff_natDegree,h.monic.leadingCoeff]
  have g := f.deriv hd (d := d^5) (by ring)
  refine ⟨H,by grind only,hm,he,?_,?_,?_⟩
  · have hl := h.left
    rw [← hz,← hw,g.eval,f.eval] at hl
    apply mul_left_cancel₀ (pow_ne_zero 6 hd)
    linear_combination hl
  · have hr := h.right
    rw [← hz,← hw,g.eval,f.eval] at hr
    apply mul_left_cancel₀ (pow_ne_zero 6 hd)
    linear_combination hr
  obtain ⟨U,V,r,hu,hv,he',hr,hc⟩ := h.clock
  obtain ⟨P,hp,hp',hu'⟩ := rescale a hd hu
  obtain ⟨Q,hq,hq',hv'⟩ := rescale a hd hv
  have hr' := pow_ne_zero 15 hd
  refine ⟨P,Q,r/d^15,hp'.trans_le hu,hq'.trans_le hv,hu'.trans (he'.trans hv'.symm),
    div_ne_zero hr hr',?_⟩
  have h₁ : affine d a-C z = C d*(X-C 1) := by rw [← hz,affine,map_add,map_mul C d 1]; ring
  have h₂ : affine d a-C w = C d*(X-C (-1)) := by rw [← hw,affine,map_add,map_mul C d (-1)]; ring
  have hh := congrArg (fun p : Polynomial F => p.comp (affine d a)) hc
  unfold Scaled at f g hp hq
  simp only [sub_comp,mul_comp,add_comp,C_comp,pow_comp,X_comp,h₁,h₂,f,g,hp,hq,map_pow] at hh
  apply mul_left_cancel₀ (pow_ne_zero 15 (C_ne_zero.mpr hd))
  rw [show C d^15*C (r/d^15) = C r by rw [← map_pow,← map_mul,mul_div_cancel₀ _ hr']]
  linear_combination hh

end J2.Twenty345.Twins
