module

public import J2.ThreeCycle.Amplitude

/-! # Noncancellation of two moments from a pair of cubic orbits -/

@[expose] public section
noncomputable section
namespace J2.ThreeCycle
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {α β J x y p q u v a b c d : K}

/-- A law on the two coefficients of one sixfold point. The Jacobian here
is that of the parent chart, before ramification of degree three. -/
def Law (J a b : K) := a ≠ 0 ∧ (J*a^2+3*b)^2+3*b^2 = 0

theorem quadratic_sum (hv : v ≠ 0) (he : (u+v)^2 = 6*u*v) (hn : x ≠ 0)
    (hs : u^2*x^2 + v^2*y^2 = 0) :
    x+y ≠ 0 ∧ (x^2+y^2)^2+12*x^2*y^2 = 0 := by
  have hh : (x^2+y^2)^2+12*x^2*y^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hv)
    linear_combination x^4*(u^2+4*u*v+v^2)*he + (v^2*y^2-u^2*x^2+14*x^2*v^2)*hs
  refine ⟨?_,hh⟩
  intro hz
  rw [show y = -x by linear_combination hz] at hh
  apply pow_ne_zero 4 hn
  linear_combination hh/16

theorem law (ha : α ≠ 0) (hb : β ≠ 0) (hj : J ≠ 0) (hv : v ≠ 0)
    (hne : u ≠ v) (he : (u+v)^2 = 6*u*v)
    (hx : 162*α^3*x^2*(u^2*(u-v)^3) = 3*J*β)
    (hy : 162*α^3*y^2*(v^2*(v-u)^3) = 3*J*β)
    (hp : 3*p = -(3*J)*x^2) (hq : 3*q = -(3*J)*y^2) :
    Law J (3*(x+y)) (3*(p+q)) := by
  have hn : x ≠ 0 := by rintro rfl; simp [hj,hb] at hx
  have h : u^2*x^2 + v^2*y^2 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 3 (sub_ne_zero.mpr hne)))
    linear_combination (hx-hy)/162
  obtain ⟨hn',hs⟩ := quadratic_sum hv he hn h
  refine ⟨mul_ne_zero (by norm_num) hn',?_⟩
  rw [show p = -J*x^2 by linear_combination hp/3,show q = -J*y^2 by linear_combination hq/3]
  linear_combination 27*J^2*hs

theorem Law.incompatible (h : Law J a b) (g : Law J c d)
    (hj : J ≠ 0) (h₁ : a+c = 0) (h₂ : b+d = 0) : False := by
  have he := h.2
  have hf := g.2
  rw [show c = -a by linear_combination h₁,show d = -b by linear_combination h₂] at hf
  have hz : b = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hj (pow_ne_zero 2 h.1))
    linear_combination (he-hf)/12
  rw [hz] at he
  simp [hj,h.1] at he

end J2.ThreeCycle
