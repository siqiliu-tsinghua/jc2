module

public import J2.Eightfold.Frame

/-! # The two possible cubic clocks -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Mother

variable {K : Type*} [Field K] [CharZero K] {F L W E : K[X]}

/-- The cubic after normalization when two distinct labels occur. -/
def mixed (e : K) : K[X] := 7*X^3-C (14*e+7)*X^2 + C (26*e-14)*X + C (14-12*e)

def Framed (F : K[X]) : Prop := ∃ L W, Frame F L W

theorem coordinate {u v w c k e d q : K} (hu : u ≠ v) (hv : u ≠ w) (hw : v ≠ w)
    (hf : F = (X-C u)*((X-C v)*(X-C w))) (hE : E.natDegree ≤ 1)
    (h₁ : L.natDegree = 9) (h₂ : W.natDegree = 10)
    (hc : clockOp F L W = C c) (hn : c ≠ 0) (hk : k ≠ 0)
    (hl : ∀ z, F.eval z = 0 → L.eval z*(E.eval z)^3 = k)
    (ht : ∀ z, F.eval z = 0 →
      5*(derivative F).eval z*L.eval z*(derivative E).eval z =
      -(2*(derivative (derivative F)).eval z*L.eval z +
        3*(derivative F).eval z*(derivative L).eval z)*E.eval z)
    (h : e^2+e+7 = 0) (i : d^2+d+7 = 0)
    (he : q*(E.eval u)^2 = e*(derivative F).eval u)
    (hi : q*(E.eval v)^2 = e*(derivative F).eval v)
    (hj : q*(E.eval w)^2 = d*(derivative F).eval w) :
    Framed (X^3-1 : K[X]) ∨ Framed (mixed e) := by
  let m := E.coeff 1
  let b := E.coeff 0
  have hP : E = C m*X + C b := eq_X_add_C_of_natDegree_le_one hE
  have h₀ {z} (hz : F.eval z = 0) : m*z+b ≠ 0 := by
    have := hl z hz
    rw [hP,eval_add,eval_mul,eval_C,eval_X,eval_C] at this
    exact fun h' => hk (by rw [← this,h'];ring)
  have hu' := h₀ (z:=u) (by simp [hf])
  have hv' := h₀ (z:=v) (by simp [hf])
  have hw' := h₀ (z:=w) (by simp [hf])
  simp [hf,hP] at he hi hj
  obtain ⟨hm,hor⟩ := mark_shape (m:=m) (b:=b) (q:=q) hu hv hw hu' hv' hw' h i
    (by linear_combination he) (by linear_combination hi) (by linear_combination hj)
  let j := m*w+b
  have hJ : j ≠ 0 := hw'
  let s := j/m
  let Y := C s*X + C (-b/m)
  have hs : s ≠ 0 := div_ne_zero hw' hm
  have hy : derivative Y = C s := by simp [Y]
  have hY : Y.natDegree = 1 := by
    rw [show Y = _ from rfl,natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul hs,natDegree_X]
    rw [natDegree_C_mul hs,natDegree_X,natDegree_C];decide
  have hy' : E.comp Y = C j*X := by
    have hh := congrArg (C : K →+* K[X]) (show m*s = j by unfold s; field_simp)
    have ht := congrArg (C : K →+* K[X]) (show m*(-b/m) = -b by field_simp)
    rw [map_mul] at hh
    rw [map_mul,map_neg] at ht
    rw [hP,add_comp,mul_comp,C_comp,C_comp,X_comp]
    unfold Y
    linear_combination X*hh+ht
  have hd (z : K) : (X-C z).comp Y = C s*(X-C ((m*z+b)/j)) := by
    have hh := congrArg (C : K →+* K[X])
      (show -b/m-z = -(s*((m*z+b)/j)) by unfold s; field_simp; ring)
    rw [map_sub,map_neg,map_mul] at hh
    rw [sub_comp,C_comp,X_comp]
    unfold Y
    linear_combination hh
  let x := (m*u+b)/j
  let y := (m*v+b)/j
  have hp : F.comp Y = C (s^3)*((X-C x)*(X-C y)*(X-1)) := by
    rw [hf,mul_comp,mul_comp,hd,hd,hd,show (m*w+b)/j = 1 from div_self hw',map_one,map_pow]
    unfold x y
    ring
  rcases hor with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
  · left
    have hx := congrArg (C : K →+* K[X]) (show x+y = -1 from h₃)
    have hy₀ := congrArg (C : K →+* K[X]) (show x*y = 1 from h₄)
    simp only [map_add,map_neg,map_one,map_mul] at hx hy₀
    refine normalize h₁ h₂ hc hn hk hl ht hy hY hs ?_ (pow_ne_zero 3 hs) hy' hw'
    rw [hp]
    linear_combination C (s^3)*(X-1)*(-X*hx+hy₀)
  right
  have hx := congrArg (C : K →+* K[X]) (show x+y = 2*e from h₃)
  have hy₀ := congrArg (C : K →+* K[X]) (show 7*(x*y) = 12*e-14 from h₄)
  have ha : (7:K) ≠ 0 := by norm_num
  have hh := congrArg (C : K →+* K[X]) (div_mul_cancel₀ (s^3) ha)
  refine normalize h₁ h₂ hc hn hk hl ht hy hY hs ?_
    (div_ne_zero (pow_ne_zero 3 hs) ha) hy' hw'
  rw [hp,← show C (s^3/7)*7 = C (s^3) from by rw [map_mul,map_ofNat] at hh; exact hh]
  simp only [mixed,map_add,map_sub,map_mul,map_ofNat] at hx hy₀ ⊢
  linear_combination C (s^3/7)*(X-1)*(-7*X*hx+hy₀)

end J2.Eightfold
