module

public import J2.DoubleThirteen.Top

/-! # The surviving quadratic factor on the reverse face -/

@[expose] public section
noncomputable section
namespace J2.DoubleThirteen
open Residue IntegralAxis MvPolynomial
open Octuple380 (curve openChart)
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f : Polynomial K} {a b z J v w u κ t c e : K}
  {i j l k m n p q d N : ℕ}

theorem move (t b e : K) :
    Bound outer (x K+curve t b e (y K)) (outer 0) ∧
    face outer (outer 0) (x K+curve t b e (y K)) = x K+C t*y K^2 := by
  have hl : Bound outer (y K-C b) (outer 1) :=
    (bound_y K outer).sub ((bound_C outer b).mono (by decide))
  have he : face outer (outer 1) (y K-C b) = y K := by
    rw [map_sub,(bound_C outer b).face_zero (by decide : 0 < outer 1),sub_zero,
      (isWeightedHomogeneous_X K outer 1).weightedHomogeneousComponent_same]
  constructor
  · exact (bound_x K outer).add ((((hl.pow 2).C_mul t).mono (by decide)).add
      ((bound_C outer e).mono (by decide)))
  rw [curve,map_add,map_add,(bound_C outer e).face_zero (by decide : 0 < outer 0),add_zero,
    (isWeightedHomogeneous_X K outer 0).weightedHomogeneousComponent_same,face_C_mul]
  rw [show outer 0 = (↑(2:ℕ):ℤ)*outer 1 by decide,hl.face_pow,he]

theorem adjusted_bound (hp : Bound (dir 1 1) P n) (hg : Grid P 1 2 n) (a b c : K) :
    Bound outer (adjusted a b c n P) n :=
  (chart_bound hp hg).subst (move ..).1 (bound_y _ _)

def residual (a w : K) : Polynomial K :=
  Polynomial.C (1-w*(a^2)⁻¹)*Polynomial.X^2-Polynomial.C w

def small (a w : K) : Polynomial K :=
  Polynomial.X^5*(Polynomial.C (-(a^2))^13*residual a w)

theorem shrink (ha : a ≠ 0) :
    (Polynomial.X:Polynomial K)^2-Polynomial.C (a^2)*
      (1+Polynomial.C ((a^2)⁻¹)*Polynomial.X^2) = Polynomial.C (-(a^2)) := by
  have he : Polynomial.C (a^2)*Polynomial.C ((a^2)⁻¹) = 1 := by
    rw [← map_mul,mul_inv_cancel₀ (pow_ne_zero _ ha),map_one]
  rw [mul_add,← mul_assoc,he,map_neg]
  ring

theorem rear_form (hp : Bound (dir 1 1) P n) (hg : Grid P 1 2 n)
    (hf : border P = mother a w^k) (hn : n = k*33) (ha : a ≠ 0) (b c : K) :
    border (rear n (adjusted a b c n P)) = small a w^k := by
  have h := adjusted_bound hp hg a b c
  rw [rear,h.border_reindex]
  change col _ = _
  rw [adjusted,openChart,(chart_bound hp hg).face_subst (move ..).1 (bound_y _ _),
    (move ..).2,(isWeightedHomogeneous_X K outer 1).weightedHomogeneousComponent_same,
    chart_face hp hg hf hn]
  have h₁ := shrink ha
  simp only [map_pow] at h₁
  simp only [binary,factor,map_mul,map_sub,map_add,map_pow,subst_y,subst_x,subst_C,
    col_x,col_y,col_C,h₁,small]
  congr 3
  simp only [residual,map_sub,map_one,map_mul]
  ring

end J2.DoubleThirteen
