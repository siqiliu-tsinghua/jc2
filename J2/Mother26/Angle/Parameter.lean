module

public import J2.Mother26.Angle.Coordinates
public import J2.Mother26.Angle.Identify

/-! # The six normalized square-root coefficients of the reduced angle -/

@[expose] public section
namespace J2.Mother26.Angle
open Polynomial Data

variable {K : Type*} [Field K] [CharP K 37] {f g l s : Polynomial K}

structure Image (s : Polynomial K) (u t : K) : Prop where
  nz : u ≠ 0
  root : poly t modulus = 0
  sixth : s.coeff 6 = u^6 * poly t v6
  seventh : s.coeff 7 = u^7 * poly t v7
  eighth : s.coeff 8 = u^8 * poly t v8
  ninth : s.coeff 9 = u^9 * poly t v9
  tenth : s.coeff 10 = u^10 * poly t v10
  eleventh : s.coeff 11 = u^11 * poly t v11

theorem Reduced.image (h : Reduced f g l s) :
    Image s (l.coeff 1) (parameter l.coeff) := by
  have h₆ : l.coeff 6 ≠ 0 := by
    rw [← h.dl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (Good.ne_zero h.balance.l0)
  obtain ⟨hi,hs⟩ := h.identify inputs_ok
  have hb : Holds l.coeff basis := hi.run h₆ steps_ok
  have h₁ := hb.first h₆ first first_ok
  exact ⟨h₁,hb.modulus h₁ powers_ok (by decide) modulus_ok,
    hb.value h₁ powers_ok (by decide : 6 ≤ 20) (hs 6 (by decide)) v6_ok,
    hb.value h₁ powers_ok (by decide : 7 ≤ 20) (hs 7 (by decide)) v7_ok,
    hb.value h₁ powers_ok (by decide : 8 ≤ 20) (hs 8 (by decide)) v8_ok,
    hb.value h₁ powers_ok (by decide : 9 ≤ 20) (hs 9 (by decide)) v9_ok,
    hb.value h₁ powers_ok (by decide : 10 ≤ 20) (hs 10 (by decide)) v10_ok,
    hb.value h₁ powers_ok (by decide : 11 ≤ 20) (hs 11 (by decide)) v11_ok⟩

end J2.Mother26.Angle
