module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # Evaluating a quadratic algebra at either nontrivial cube root of unity -/

@[expose] public section
noncomputable section
namespace J2.Check

abbrev Third (K : Type*) [CommRing K] := QuadraticAlgebra K (-1) (-1)

namespace Third

variable {K L : Type*} [CommRing K] [CommRing L]

def norm (x : Third K) := x.re^2-x.re*x.im+x.im^2

def lift (φ : K →+* L) (z : L) (hz : z^2+z+1 = 0) : Third K →+* L where
  toFun x := φ x.re+φ x.im*z
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      map_add,map_mul,map_neg,map_one]
    linear_combination -(φ x.im*φ y.im)*hz

theorem lift_apply (φ : K →+* L) {z : L} (hz : z^2+z+1 = 0) (x : Third K) :
    lift φ z hz x = φ x.re+φ x.im*z := rfl

theorem norm_zero (φ : K →+* L) (hi : Function.Injective φ)
    {z : L} (hz : z^2+z+1 = 0) {x : Third K} (hx : lift φ z hz x = 0) :
    norm x = 0 := by
  apply hi
  rw [norm,map_add,map_sub,map_mul,map_pow,map_pow,map_zero]
  rw [lift_apply] at hx
  linear_combination (φ x.re-(1+z)*φ x.im)*hx + (φ x.im)^2*hz

end Third
end J2.Check
