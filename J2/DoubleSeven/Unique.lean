module

public import J2.DoubleSeven.Align
public import J2.Check.Secant

/-! # Uniqueness in characteristic zero above one of the five simple marks -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven

namespace Extra

open Check TwoTwentyEight TwoTwentyEight.Angular Good IsLocalRing

variable {K : Type*} [Field K] {B : ValuationSubring K} {i j : Fin 5}
    {p ν p' ν' h r s u v k x y w₀ w₁ A t e l q n : K}
    {r' s' u' v' h' k' : ResidueField B}

variable [CharZero K]

theorem angle_data (h : Angle p ν r s) :
    Horner.val p angleCoef = 0 ∧
    (∃ a b, ν = a*b ∧ 377028*a+Horner.val p p7Coef = 0 ∧
      111712*b+Horner.val p q10Coef = 0) ∧
    754056*(p*r)+Horner.val p l6Coef = 0 ∧ 1508112*(p*s)+Horner.val p l7Coef = 0 := by
  obtain ⟨σ,g,t,rfl,rfl,hr,hs⟩ := h.data
  have d := saturated g t
  refine ⟨?_,⟨_,_,rfl,?_,?_⟩,?_,?_⟩
  · simpa only [Horner.encode_eval] using d.identity angle_ok
  · simpa only [Horner.linear_eval,Horner.val,Int.cast_ofNat,mul_zero,add_zero] using d.identity p7_ok
  · simpa only [Horner.linear_eval,Horner.val,Int.cast_ofNat,mul_zero,add_zero] using d.identity q10_ok
  · rw [hr]
    simpa only [Horner.linear_eval,Horner.val,Int.cast_ofNat,mul_zero,add_zero] using d.identity l6_ok
  · rw [hs]
    simpa only [Horner.linear_eval,Horner.val,Int.cast_ofNat,mul_zero,add_zero] using d.identity l7_ok

variable [CharP (ResidueField B) 5189]
local instance : Fact (Nat.Prime 5189) := ⟨ClockSystem.split_prime⟩

omit [CharZero K] in
theorem derivative_ne (B : ValuationSubring K) [CharP (ResidueField B) 5189] (i : Fin 5) :
    Horner.secant ((mark i).z:ResidueField B) (mark i).z angleCoef ≠ 0 := by
  let φ := ZMod.castHom (dvd_refl 5189) (ResidueField B)
  have h : ∀ j, Horner.secant ((mark j).z:Fp) (mark j).z angleCoef ≠ 0 := by decide +kernel
  simpa only [Horner.secant_map,map_natCast,map_zero] using φ.injective.ne (h i)

theorem Chosen.unique (g : Chosen B i p ν r s) (f : Chosen B i p' ν' u v) :
    p = p' ∧ ν = ν' ∧ r = u ∧ s = v := by
  obtain ⟨a,⟨x,y,h,hx,hy⟩,hr,hs⟩ := angle_data g.angle
  obtain ⟨b,⟨w,z,e,hw,hz⟩,hu,hv⟩ := angle_data f.angle
  obtain rfl := Horner.lift_unique g.mark f.mark a b (derivative_ne B i)
  have hp := g.mark.ne (matched i).1
  refine ⟨rfl,?_,mul_left_cancel₀ hp ?_,mul_left_cancel₀ hp ?_⟩
  · have hxw : x = w := by linear_combination (hx-hw)/377028
    have hyz : y = z := by linear_combination (hy-hz)/111712
    rw [h,e,hxw,hyz]
  · linear_combination (hr-hu)/754056
  · linear_combination (hs-hv)/1508112

end Extra

end J2.DoubleSeven
