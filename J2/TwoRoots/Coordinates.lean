module

public import J2.TwoRoots.Linear
public import J2.Coefficients.Scale

/-! # Exact coordinates near the original axis in §2.4

Write the accumulated translation as a-acX+LX²+MX³+X⁴r.
The inverse coordinates w=W/X and V have, respectively, a simple pole
and a regular initial value. We retain the cubic term of the translation.
-/

@[expose] public section
noncomputable section
namespace J2.TwoRoots
open MvPolynomial

structure Coords (K : Type*) [Field K] where
  a : K
  t : K
  c : K
  L : K
  M : K
  r : Polynomial K
  unit : a*t = 1

variable {K : Type*} [Field K]

namespace Coords

variable (s : Coords K)

theorem an : s.a ≠ 0 := left_ne_zero_of_mul (s.unit ▸ one_ne_zero : s.a*s.t ≠ 0)
theorem tn : s.t ≠ 0 := right_ne_zero_of_mul (s.unit ▸ one_ne_zero : s.a*s.t ≠ 0)

def u := s.L*s.c-s.M

def shift : Plane K :=
  C s.a-C (s.a*s.c)*x K+C s.L*x K^2+C s.M*x K^3+x K^4*along s.r

def Z := y K-along s.r

def eta := -C s.L-C s.M*x K+x K^2*s.Z

def Y := x K*s.eta

def slope := C s.c+C s.t*s.Y

def W := 1-x K*s.slope

def V := s.W*(s.W*(s.Z+C s.c*(C s.M-x K*s.Z)-C s.t*s.eta^2)-C s.u*s.slope)

open Polynomial in
theorem choose (h : Polynomial K) (hh : h.eval 0 ≠ 0) :
    ∃ s : Coords K, along h = s.shift := by
  have he (p : Polynomial K) : ∃ r, p = Polynomial.C (p.eval 0)+Polynomial.X*r := by
    have hv : Polynomial.X ∣ p-Polynomial.C (p.eval 0) := by
      rw [X_dvd_iff]
      simp [coeff_zero_eq_eval_zero]
    obtain ⟨r,hr⟩ := hv
    exact ⟨r,by linear_combination hr⟩
  obtain ⟨p,hp⟩ := he h
  obtain ⟨q,hq⟩ := he p
  obtain ⟨d,hd⟩ := he q
  obtain ⟨r,hr⟩ := he d
  refine ⟨⟨h.eval 0,(h.eval 0)⁻¹,-(p.eval 0)/h.eval 0,q.eval 0,d.eval 0,r,
    mul_inv_cancel₀ hh⟩,?_⟩
  simp only [shift,mul_div_cancel₀ _ hh,map_neg]
  conv_lhs => rw [hp,hq,hd,hr]
  simp only [map_add,map_mul,along_C,along_X]
  ring

theorem unit_C : C s.a * C s.t = (1:Plane K) := by rw [← map_mul,s.unit,map_one]

theorem shift_eq : -C s.a*s.W+s.shift = x K^4*y K := by
  simp only [W,slope,Y,eta,Z,shift,map_mul]
  linear_combination x K^2*(y K*x K^2-along s.r*x K^2-C s.L-C s.M*x K)*s.unit_C

theorem V_eq : x K^3*s.V = s.W^3*s.Y+C s.L*x K*s.W^2-C s.u*x K^2*s.W := by
  have he : s.eta+C s.L-x K*s.slope*s.eta =
      C s.u*x K+x K^2*(s.Z+C s.c*(C s.M-x K*s.Z)-C s.t*s.eta^2) := by
    simp only [slope,Y,eta,u,map_sub,map_mul]
    ring
  have ht : s.W*s.eta+C s.L =
      C s.u*x K+x K^2*(s.Z+C s.c*(C s.M-x K*s.Z)-C s.t*s.eta^2) := by
    rw [← he,W]; ring
  unfold V Y
  have hw : s.W = 1-x K*s.slope := rfl
  linear_combination -x K*s.W^2*ht - C s.u*x K^2*s.W*hw

theorem W0 : border s.W = 1 := by simp [W]

theorem W_ne : s.W ≠ 0 := by
  intro h
  have := s.W0
  rw [h,map_zero] at this
  exact zero_ne_one this

theorem V0 : ∃ d : K, border s.V = Polynomial.X + Polynomial.C d := by
  refine ⟨-s.r.eval 0+s.c*s.M-s.t*s.L^2-s.u*s.c,?_⟩
  simp [V,W0,slope,Y,eta,Z,border_along]
  ring

theorem V1 : (border (pderiv 0 s.V)).natDegree ≤ 1 := by
  simp [V,W,slope,Y,eta,Z,border_along,along_dx,map_ofNat]
  generalize s.r.eval 0 = b
  generalize (Polynomial.derivative s.r).eval 0 = d
  let a := -b+s.c*s.M-s.t*s.L^2
  let v := -d+s.c*b-2*s.t*s.L*s.M-a*s.c+s.u*s.t*s.L-(a-s.u*s.c)*s.c
  suffices h : (Polynomial.C v - Polynomial.C (3*s.c)*Polynomial.X).natDegree ≤ 1 by
    convert h using 2
    simp only [v,a,map_mul,map_sub,map_add,map_neg,map_pow,map_ofNat]
    ring
  apply le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
  exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)

end Coords
end J2.TwoRoots
