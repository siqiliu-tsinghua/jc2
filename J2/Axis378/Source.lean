module

public import J2.Axis378.Terms

/-! # The two extreme coefficients of the cubic source -/

@[expose] public section
noncomputable section
namespace J2.Axis378
open Residue Poles
open scoped Classical

open IntegralAxis IntegralThree TwoRoots MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T : Plane K} {f g A B R : Polynomial K}
    {z a b c d u v w J : K} {i j m n k e : ℕ}

def supportD : Mask := fun i j => decide (i+4*j ≤ 12)

structure Source (D : Plane K) : Prop where
  fits : Fits D supportD
  top : entry D 12 0 ≠ 0
  next : entry D 8 1 ≠ 0

variable {D : Plane K}

theorem Source.vanish (h : Source D) (hij : 12 < i+4*j) : entry D i j = 0 := by
  by_contra he
  exact hij.not_ge (of_decide_eq_true (h.fits i j he))

theorem Model.extremes [CharZero K] (h : Model F G R J) : Source (jac F G) := by
  rw [h.source]
  have hv : (y K+along R)^3 = along (R^3)*y K^0 +
      C (3:K)*(along (R^2)*y K^1) + C (3:K)*(along R*y K^2) + along (1:Polynomial K)*y K^3 := by
    simp only [map_pow,map_ofNat,map_one]
    ring
  have hn : R ≠ 0 := by intro h₀; have := h.degree; simp [h₀] at this
  refine ⟨?_,?_,?_⟩
  · have hb : Bound (dir 1 4) (C J*(y K+along R)^3) 12 :=
      (((bound_y K (dir 1 4)).add (along_degree h.degree.le _)).pow 3).C_mul J
    intro i j he
    have hw := hb _ (mem_support_iff.mpr he)
    rw [wt_dir,idx_left,idx_right] at hw
    exact decide_eq_true (by omega : i+4*j ≤ 12)
  · rw [entry_scale,hv,← slice_coeff]
    simp only [slice_add,slice_scale,slice_along_term]
    norm_num [h.jn]
    have hs := Polynomial.leadingCoeff_ne_zero.mpr (pow_ne_zero 3 hn)
    rw [Polynomial.leadingCoeff,Polynomial.natDegree_pow,h.degree] at hs
    exact hs
  rw [entry_scale,hv,← slice_coeff]
  simp only [slice_add,slice_scale,slice_along_term]
  norm_num [h.jn]
  have hs := Polynomial.leadingCoeff_ne_zero.mpr (pow_ne_zero 2 hn)
  rw [Polynomial.leadingCoeff,Polynomial.natDegree_pow,h.degree] at hs
  exact hs

end J2.Axis378
