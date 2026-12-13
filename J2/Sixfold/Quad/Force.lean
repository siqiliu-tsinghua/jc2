module

public import J2.Sixfold.Quad.Extract
public import J2.Sixfold.Quad.Certificate

/-! # The cubic is odd, the other two polynomials are even -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Quad

variable {K : Type*} [Field K] [CharZero K] {x y z a b c d t u v w : K}

set_option maxHeartbeats 800000 in
theorem eliminate (h : Divides x y z a b c d) (g : High x y z a b c d t u v w) :
    Relations x y z := by
  have ha : a = -16*x := by linear_combination h.f₆
  subst a
  have hb : b = 16*x^2-16*y-56 := by linear_combination h.f₅
  subst b
  have hc : c = -16*x^3+32*x*y+56*x-16*z := by linear_combination h.f₄
  subst c
  have hd : d = 16*x^4-48*x^2*y-56*x^2+32*x*z+16*y^2+56*y+70 := by linear_combination h.f₃
  subst d
  refine ⟨by linear_combination -h.f₀,by linear_combination -h.f₁,by linear_combination -h.f₂,?_⟩
  have hu := g.h₈
  subst u
  have hv : v = -2*t*x-1024*x := by linear_combination g.h₇
  subst v
  have hw : w = 3*t*x^2-2*t*y-4*t+2560*x^2-1024*y-1792 := by linear_combination g.h₆
  subst w
  apply mul_left_cancel₀ (by norm_num : (512:K) ≠ 0)
  linear_combination -(-3*x^4+4*x^2+2*x*z+3*y^2+8*y+6)*g.h₅ +
    (-4*x^3+6*x*y+8*x-2*z)*g.h₄

open Polynomial

theorem forced {U V W₀ : Polynomial K} (hu : U.natDegree = 3) (hv : V.natDegree = 4)
    (hw : W₀.natDegree ≤ 2) (hm : U.Monic) (he : U*V = seven K)
    (hr : (W₀*U^2-V^2-C t*(Twisted.quad K)^4).natDegree ≤ 3) :
    U.coeff 2 = 0 ∧ U.coeff 0 = 0 ∧ V.coeff 3 = 0 ∧ V.coeff 1 = 0 ∧ W₀.coeff 1 = 0 := by
  obtain ⟨hn,h⟩ := extract hu hv hm he
  have g := upper hu hv hw hm hn hr
  obtain ⟨hx,hz⟩ := (eliminate h g).odd
  have ha : V.coeff 3 = 0 := by linear_combination h.f₆ - 16*hx
  have hc : V.coeff 1 = 0 := by
    linear_combination h.f₄ - V.coeff 2*hx - U.coeff 1*ha - 16*hz
  have hv₁ : W₀.coeff 1 = 0 := by
    linear_combination g.h₇ - 2*W₀.coeff 2*hx + 32*ha
  exact ⟨hx,hz,ha,hc,hv₁⟩

end J2.Sixfold.Quad
