module

public import J2.FourClusters.Aligned
public import J2.Quintic.Shift
public import Mathlib.Algebra.CharZero.Infinite

/-! # Clearing the substitution on the quartic gives an identity of degree eight -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V W : Plane K}
  {J u v w a b c d e l r s t z : K} {f g : K[X]} {i j n m : ℕ}

open GD (Agree)

variable {G : Quart K} {A B : Cubic K}

open MvPolynomial (pderiv)

def plug (t z : K) : Plane K →ₐ[K] K :=
  MvPolynomial.aeval fun i : Fin 2 => if i = 0 then t else z

@[simp] theorem plug_x (t z : K) : plug t z (x K) = t := by simp [plug,x]
@[simp] theorem plug_y (t z : K) : plug t z (y K) = z := by simp [plug,y]
@[simp] theorem plug_C (t z a : K) : plug t z (MvPolynomial.C a) = a :=
  MvPolynomial.aeval_C _ _

@[simp] theorem plug_vertical (t z : K) (f : K[X]) : plug t z (vertical f) = f.eval z := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,hf,hg,eval_add]
  | monomial i a => rw [← C_mul_X_pow_eq_monomial]; simp

theorem Identity.along (h : Identity U V W J) (he : plug t z U = 0) :
    plug t z V * plug t z (jac U W) = J*t^2 := by
  obtain ⟨P,Q,c,h⟩ := h
  have ht := congrArg (plug t z) h
  simp only [jac,map_add,map_sub,map_mul,map_pow,MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_C,plug_C,plug_x,he,zero_mul,zero_add,add_zero] at ht ⊢
  linear_combination ht

theorem Aligned.along (h : Aligned G A B l J) (he : G.poly.eval z + l*t*z = 0) :
    (A.poly.eval z+A.t*t)*(l*z*(derivative B.poly).eval z-
      ((derivative G.poly).eval z+l*t)*B.t) = J*t^2 := by
  have ht := h.source.along (t := t) (z := z) (by simpa [Quart.plane] using he)
  have hx : pderiv 0 (x K) = 1 := by simp [x]
  have hy : pderiv 1 (y K) = 1 := by simp [y]
  have h₁ : pderiv 0 (y K) = 0 := by simp [y]
  have h₂ : pderiv 1 (x K) = 0 := by simp [x]
  simpa [jac,Quart.plane,Cubic.plane,vertical_dx,vertical_dy,hx,hy,h₁,h₂,mul_comm z l] using ht

def numerator (G : Quart K) (A : Cubic K) (l : K) :=
  C A.t*G.poly-C l*X*A.poly

def tangentNumerator (G : Quart K) (B : Cubic K) (l : K) :=
  C B.t*(X*derivative G.poly-G.poly)-C l*X^2*derivative B.poly

theorem Aligned.cleared (h : Aligned G A B l J) (he : G.poly.eval z + l*t*z = 0) :
    l*(numerator G A l).eval z*(tangentNumerator G B l).eval z = J*(G.poly.eval z)^2 := by
  have ht := h.along he
  simp only [numerator,tangentNumerator,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
  rw [eq_neg_of_add_eq_zero_left he]
  linear_combination l^2*z^2*ht

theorem Aligned.factor [CharZero K] (h : Aligned G A B l J) :
    C l*numerator G A l*tangentNumerator G B l = C J*G.poly^2 := by
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  apply Polynomial.funext
  intro z
  simp only [eval_mul,eval_X,eval_C,eval_pow]
  by_cases hz : z = 0
  · simp [hz]
  have he : G.poly.eval z+l*(-G.poly.eval z/(l*z))*z = 0 := by
    rw [mul_comm l,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero h.pair.ln hz),add_neg_cancel]
  rw [h.cleared he]

end J2.FourClusters
