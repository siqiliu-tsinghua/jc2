module

public import J2.FourClusters.Eliminate

/-! # Two monic factors of the square with matched upper coefficients -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V W : Plane K}
  {J u v w a b c d e l r s t z : K} {f g : K[X]} {i j n m : ℕ}

open GD (Agree)

variable {G : Quart K} {A B : Cubic K}

theorem Pair.source {k o : K} (h : Pair J l a b k o) : J = l*o*(3*b) := by
  obtain ⟨_,_,hv⟩ := h.values
  linear_combination hv.jac

theorem Pair.other {k o : K} (h : Pair J l a b k o) : o ≠ 0 := by
  intro he
  exact h.jn (by rw [h.source,he]; ring)

theorem numerator_form (hr : A.t*G.g₃-l*A.b = A.outer l*(3*r))
    (hs : A.t*G.g₂-l*A.c = A.outer l*(3*s))
    (hv : A.t*G.g₁-l*A.d = A.outer l*v) (hw : A.t*G.g₀ = A.outer l*w) :
    numerator G A l = C (A.outer l)*(Quart.mk (3*r) (3*s) v w).poly := by
  have h₁ := congrArg C hr
  have h₂ := congrArg C hs
  have h₃ := congrArg C hv
  have h₄ := congrArg C hw
  simp only [numerator,Quart.poly,Cubic.poly,Cubic.outer,map_mul,map_sub] at *
  linear_combination X^3*h₁+X^2*h₂+X*h₃+h₄

theorem tangent_form (hr : B.t*G.g₃-l*B.b = (3*B.outer l)*r)
    (hs : B.t*G.g₂-l*B.c = (3*B.outer l)*s) (hz : -B.t = (3*B.outer l)*z) :
    tangentNumerator G B l = C (3*B.outer l)*(Quart.mk (2*r) s 0 (z*G.g₀)).poly := by
  have h₁ := congrArg C hr
  have h₂ := congrArg C hs
  have h₃ := congrArg C hz
  norm_num [tangentNumerator,Quart.poly,Cubic.poly,Cubic.outer,derivative_mul,
    derivative_pow,map_ofNat] at *
  linear_combination 2*X^3*h₁+X^2*h₂+C G.g₀*h₃

/-- Both monic factors of the square are constrained in their two
highest nonleading coefficients. The scalar z is the constant ratio
of the derivative factor to the original quartic when G(0) is nonzero. -/
structure Balance (G : Quart K) (z r s v w : K) : Prop where
  constant : z*w = G.g₀
  product : (Quart.mk (3*r) (3*s) v w).poly*(Quart.mk (2*r) s 0 (z*G.g₀)).poly = G.poly^2

theorem Aligned.balance [CharZero K] (h : Aligned G A B l J) :
    ∃ z r s v w, -B.t = 3*B.outer l*z ∧
      A.t*G.g₃-l*A.b = A.outer l*(3*r) ∧ A.t*G.g₂-l*A.c = A.outer l*(3*s) ∧
      A.t*G.g₁-l*A.d = A.outer l*v ∧ B.t*G.g₃-l*B.b = (3*B.outer l)*r ∧
      B.t*G.g₂-l*B.c = (3*B.outer l)*s ∧ Balance G z r s v w := by
  let z := -B.t/(3*B.outer l)
  let r := (B.t*G.g₃-l*B.b)/(3*B.outer l)
  let s := (B.t*G.g₂-l*B.c)/(3*B.outer l)
  let v := (A.t*G.g₁-l*A.d)/A.outer l
  let w := A.t*G.g₀/A.outer l
  have ha := h.pair.other
  have hb := h.pair.outside
  have hn := mul_ne_zero (by norm_num : (3:K) ≠ 0) hb
  have hz : -B.t = (3*B.outer l)*z := (mul_div_cancel₀ _ hn).symm
  have hb₁ : B.t*G.g₃-l*B.b = (3*B.outer l)*r := (mul_div_cancel₀ _ hn).symm
  have hb₂ : B.t*G.g₂-l*B.c = (3*B.outer l)*s := (mul_div_cancel₀ _ hn).symm
  have hv : A.t*G.g₁-l*A.d = A.outer l*v := (mul_div_cancel₀ _ ha).symm
  have hw : A.t*G.g₀ = A.outer l*w := (mul_div_cancel₀ _ ha).symm
  have hs : B.outer l*A.t-A.outer l*B.t = l*(B.outer l*A.a-A.outer l*B.a) := by
    unfold Cubic.outer; ring
  have ha₁ : A.t*G.g₃-l*A.b = A.outer l*(3*r) := by
    apply mul_left_cancel₀ hb
    linear_combination G.g₃*hs-l*h.first+A.outer l*hb₁
  have ha₂ : A.t*G.g₂-l*A.c = A.outer l*(3*s) := by
    apply mul_left_cancel₀ hb
    linear_combination G.g₂*hs-l*h.second+A.outer l*hb₂
  refine ⟨z,r,s,v,w,hz,ha₁,ha₂,hv,hb₁,hb₂,?_,?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero ha hn)
    linear_combination -A.outer l*w*hz - G.g₀*h.pair.scale + B.t*hw
  have h₀ := h.factor
  rw [numerator_form ha₁ ha₂ hv hw,tangent_form hb₁ hb₂ hz] at h₀
  apply mul_left_cancel₀ (C_ne_zero.mpr h.pair.jn)
  simp only [h.pair.source,map_mul] at h₀ ⊢
  linear_combination h₀

end J2.FourClusters
