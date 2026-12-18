module

public import J2.Twenty345.Five.Long

/-! # Transport the long case to the ordered centres zero and one -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Five
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Pivot

variable {F : Type*} [Field F] [CharP F 5] {G U V E : Polynomial F} {z w r : F} {j : ℕ}

omit [CharP F 5] in
theorem Long.move (p : Long G j z w) : ∃ H : Polynomial F, Long H j 0 1 := by
  let d := w-z
  have hd : d ≠ 0 := sub_ne_zero.mpr p.ne.symm
  have hz : d*0+z = z := by ring
  have hw : d*1+z = w := by unfold d;ring
  have h₀ : affine d z-C z = C d*(X-C 0) := by simp [affine]
  have h₁ : affine d z-C w = C d*(X-C 1) := by rw [← hw,affine,map_add,map_mul C d 1];ring
  obtain ⟨H,f,ht,hg⟩ := rescale z hd p.degree.le
  have he : H.natDegree = 6+j := ht.trans p.degree
  have hm : H.Monic := by
    rw [Monic,← coeff_natDegree,he,hg,← p.degree,coeff_natDegree,p.monic.leadingCoeff]
  have g := f.deriv hd (d := d^(5+j)) (by rw [← pow_succ'];congr 1;omega)
  have hj := p.bound
  have hn : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  refine ⟨H,hm,he,zero_ne_one,hj,?_,?_,?_,?_⟩
  · intro h
    apply p.left
    exact (congrArg (fun x => G.eval x) hz.symm).trans ((f.eval 0).trans (by rw [h,mul_zero]))
  · intro h
    apply p.right
    exact (congrArg (fun x => G.eval x) hw.symm).trans ((f.eval 1).trans (by rw [h,mul_zero]))
  · obtain ⟨E,hE,P,hP⟩ := p.low
    obtain ⟨D,hD,hD',_⟩ := rescale z hd hE
    have hh := congrArg (fun p : Polynomial F => p.comp (affine d z)) hP
    unfold Scaled at f hD
    simp only [sub_comp,mul_comp,pow_comp,X_comp,C_comp,h₀,h₁,hD,f,map_pow,mul_pow] at hh
    let u := C ((d^5)⁻¹)
    have hu : u*C d^5 = 1 := by
      rw [← map_pow]
      exact (map_mul C _ _).symm.trans ((congrArg C (inv_mul_cancel₀
        (pow_ne_zero _ hd))).trans (map_one _))
    refine ⟨u*D,(natDegree_C_mul_le _ _).trans (hD'.trans_le hE),?_⟩
    apply ((hd.isUnit.map C).pow (6+j)).dvd_mul_left.mp
    refine ⟨C d^5*P.comp (affine d z),?_⟩
    linear_combination hh - C d^(1+j)*D*(X-C 1)^j*hu
  obtain ⟨U,V,r,hr,hU,hV,hU',hc⟩ := p.clock
  obtain ⟨P,hp,hp',hP⟩ := rescale z hd hU
  obtain ⟨Q,hq,hq',_⟩ := rescale z hd (show V.natDegree ≤ 4-j by omega)
  have hr' := pow_ne_zero 15 hd
  refine ⟨P,Q,r/d^15,div_ne_zero hr hr',hp'.trans_le hU,hq'.trans_lt hV,hP.trans hU',?_⟩
  have hh := congrArg (fun p : Polynomial F => p.comp (affine d z)) hc
  unfold Scaled at f g hp hq
  simp only [sub_comp,mul_comp,add_comp,C_comp,pow_comp,X_comp,h₀,h₁,f,g,hp,hq,map_pow] at hh
  apply mul_left_cancel₀ (pow_ne_zero 15 (C_ne_zero.mpr hd))
  rw [show C d^15*C (r/d^15) = C r by rw [← map_pow,← map_mul,mul_div_cancel₀ _ hr']]
  rcases hn with rfl|rfl|rfl <;> linear_combination hh

end J2.Twenty345.Five
