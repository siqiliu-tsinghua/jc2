module

public import J2.DoubleSeven.Ratio

/-! # Scaling the two offsets and relating them by a square root -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {a b c d h r s u v w e l q t R U n x y : K}

namespace Extra
variable {k A B : K}

def adjust {K : Type*} [CommRing K] (h r u : K) := (1-h)*gap₂ h r u

def slopeSkew {K : Type*} [CommRing K] (h r u k A l t : K) :=
  (1-k)*((h^2*(u-1)-k*(r-1))*A+l*(-h^2*(u-1)+h^2+h*(r-1)-h)+h*t)+k*A*l

structure Linked (h r u x y e l t k A n : K) : Prop where
  ratio : k^2*(r-1) = h^2*(u-1)
  inverse : (1-k)*n = 1
  left : A = h*x+adjust h r u
  right : k*A = y+adjust h r u
  step : (1-k)*A = (1-h)*l-h*e
  skew : slopeSkew h r u k A l t = 0

private theorem scale_skew
    (hk : (1-k)*n = 1) (hb : n*diff d (d*h) (d^2*l) = d^3*A) :
    (1-k)*skew d (d*h) (d^2*(r-1)) (d^2*h^2*(u-1)) (d^2*l) (d^3*t) n =
      d^5*slopeSkew h r u k A l t := by
  have hl : n-1 = k*n := by linear_combination hk
  have ho : (1-k)*(n-1) = k := by rw [hl]; linear_combination k*hk
  unfold skew slopeSkew
  linear_combination ((1-k)*(d^2*h^2*(u-1)-k*d^2*(r-1))+k*d^2*l)*hb -
    (1-k)*diff d (d*h) (d^2*l)*d^2*(r-1)*hl +
    n*diff d (d*h) (d^2*l)*d^2*l*ho

theorem CubicRows.normal
    (g : CubicRows c d (d*h) a b w (d^2*(r-1)) (d^2*h^2*(u-1)) (d^2*l) (d^3*t))
    (hd : d ≠ 0) (he : d*e = 1) (hh : h ≠ 1) (hr : r-1 ≠ 0)
    (hx : x = e*(c-1)-l) (hy : y = h*(e*(c-1)+e)-l) :
    ∃ k A, Linked h r u x y e l t k A (a+c) := by
  have hz : d-d*h ≠ 0 := by
    rw [show d-d*h = d*(1-h) by ring]
    exact mul_ne_zero hd (sub_ne_zero.mpr hh.symm)
  have hr' : h^2*(u-1)*(a+c)^2 = (r-1)*(a+c-1)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination g.ratio hz
  have hn : a+c ≠ 0 := by
    intro h₀
    rw [h₀] at hr'
    simp at hr'
    exact hr hr'.symm
  let k := (a+c-1)/(a+c)
  have hk : k*(a+c) = a+c-1 := div_mul_cancel₀ _ hn
  have hk' : (1-k)*(a+c) = 1 := by linear_combination -hk
  let A := h*x+adjust h r u
  have hb : (a+c)*diff d (d*h) (d^2*l) = d^3*A := by
    rw [sub_eq_zero.mp g.link]
    unfold A adjust gap₂ offset
    rw [hx]
    linear_combination -d^2*h*(c-1)*he
  have ht : (1-k)*A = (1-h)*l-h*e := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hd)
    have hf : d^3*((1-h)*l-h*e) = diff d (d*h) (d^2*l) := by
      unfold diff
      linear_combination -d^2*h*he
    rw [hf,mul_left_comm,← hb,← mul_assoc,hk',one_mul]
  refine ⟨k,A,?_,hk',rfl,?_,ht,?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [mul_right_comm,← mul_pow,hk]
    linear_combination -hr'
  · have ha : A = h*x+adjust h r u := rfl
    linear_combination ha-ht+h*hx-hy
  · refine (mul_eq_zero.mp (show d^5*slopeSkew h r u k A l t = 0 from ?_)).resolve_left
      (pow_ne_zero _ hd)
    rw [← scale_skew hk' hb,g.cubic hz,mul_zero]

end Extra

end J2.DoubleSeven
