module

public import J2.Pair400.Flip

/-! # 物理坐标下的代入恒等式 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open MvPolynomial TwoRoots
variable {L : Type*} [Field L] {φ : K →+* L} {u v τ : L} {A : ℤ}

def atLine (φ : K →+* L) (u : L) (p : K[X]) := atPair φ u 0 (along p)

theorem line (φ : K →+* L) (u v : L) (p : K[X]) :
    atPair φ u v (along p) = atLine φ u p := by
  unfold atLine
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial i c => simp [← Polynomial.C_mul_X_pow_eq_monomial]

theorem line_base (h : τ = (u-1)*φ d⁻¹) (ht : τ ≠ 0) :
    atLine φ (u/τ) (Pair400.base d) = u/τ^2 := by
  have hn : φ d ≠ 0 := by
    intro hz
    simp [h,map_inv₀,hz] at ht
  have he : τ*φ d = u-1 := by rw [h,map_inv₀,mul_assoc,inv_mul_cancel₀ hn,mul_one]
  simp only [atLine,Pair400.base,map_mul,map_sub,along_X,along_C,at_x,at_C]
  field_simp
  linear_combination -u*he

theorem Bridge.physical (h : Bridge P R r d p) (φ : K →+* L) (u v : L) :
    atPair φ u ((atLine φ u (Pair400.base d))^5*v-atLine φ u p) R =
      (atLine φ u (Pair400.base d))^(5*r)*atPair φ u v P := by
  have he := congrArg (atPair φ u v) h.raw
  simp only [scaleY,translateY,at_subst,at_x,at_y,map_add,map_mul,map_pow,map_neg,line,
    sub_eq_add_neg] at he ⊢
  exact he

def levelY (φ : K →+* L) (p : K[X]) (τ u v : L) :=
  (v+τ*atLine φ (u/τ) p)*(τ^9/u^5)

theorem Bridge.value (h : Bridge P R r d p) (φ : K →+* L) (u v : L)
    (he : (u-1)*φ d⁻¹ = τ) (ht : τ ≠ 0) (hu : u ≠ 0) :
    atPair φ u v (faceSide d r R) =
      u^(5*r)*atPair φ (u/τ) (levelY φ p τ u v) P := by
  have hh := h.physical φ (u/τ) (levelY φ p τ u v)
  rw [line_base he.symm ht,show (u/τ^2)^5*levelY φ p τ u v-atLine φ (u/τ) p = v/τ by
    unfold levelY
    field_simp
    ring] at hh
  rw [faceSide,at_swing h.cap _ _ _ he ht,hh,← mul_assoc,
    show 10*r = 2*(5*r) by omega,pow_mul,← mul_pow,mul_div_cancel₀ _ (pow_ne_zero _ ht)]

theorem Bridge.scaled (h : Bridge P R r d p) (φ : K →+* L) (u v : L)
    (he : (u-1)*φ d⁻¹ = τ) (ht : τ ≠ 0) :
    atPair φ u v (faceSide d r R) =
      τ^(10*r)*atPair φ (u/τ) (v/τ) R :=
  at_swing h.cap φ _ _ he ht

end J2.Pair400
