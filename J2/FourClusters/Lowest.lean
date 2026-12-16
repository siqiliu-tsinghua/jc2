module

public import J2.FourClusters.Intersection

/-! # The first nonzero weighted Jacobian at the intersection has weight six -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V W : Plane K}
  {J u v w a b c d e l r s t z : K} {f g : K[X]} {i j n m : ℕ}

open GD (Agree)

variable {G : Quart K} {A B : Cubic K}

variable {p q k o : K}

open MvPolynomial

theorem lowest (h : Identity U V (W+MvPolynomial.C d) J)
    (hu : IsWeightedHomogeneous (inward 1 3) U (-4))
    (hv : IsWeightedHomogeneous (inward 1 3) V (-3))
    (hw : IsWeightedHomogeneous (inward 1 3) W (-3)) :
    jac (U*V) W = MvPolynomial.C J*x K^2 := by
  obtain ⟨P,Q,c,h⟩ := h
  rw [jac_add_left,jac_C_left,add_zero,← add_assoc,jac_add_right,jac_C_right,add_zero,
    mul_add] at h
  have hb := bound_of_homogeneous hu
  have h₁ := (hb.mul (hb.mul (nonpos P 1 3)))
  have h₂ := hb.mul (nonpos Q 1 3)
  have h₃ : Bound (inward 1 3) (U*(U*P)+U*V) (-7) :=
    (h₁.mono (by decide)).add (bound_of_homogeneous (hu.mul hv))
  have h₄ : Bound (inward 1 3) (U*Q+W) (-3) :=
    (h₂.mono (by decide)).add (bound_of_homogeneous hw)
  have hf : face (inward 1 3) (-7) (U*(U*P)+U*V) = U*V := by
    rw [map_add,h₁.face_zero (by decide),zero_add]
    exact (hu.mul hv).weightedHomogeneousComponent_same
  have hg : face (inward 1 3) (-3) (U*Q+W) = W := by
    rw [map_add,h₂.face_zero (by decide),zero_add]
    exact hw.weightedHomogeneousComponent_same
  have ht := h₃.face_jac h₄
  rw [h,hf,hg] at ht
  exact ht.symm.trans (((isWeightedHomogeneous_X K (inward 1 3) 0).pow 2).C_mul
    J).weightedHomogeneousComponent_same

theorem intersection_row (h : Identity
    (y K^4+MvPolynomial.C l*x K*y K)
    (MvPolynomial.C a*y K^3+MvPolynomial.C k*x K)
    (MvPolynomial.C b*y K^3+MvPolynomial.C d+MvPolynomial.C t*x K) J) :
    3*b*(k+l*a)-7*a*t = 0 := by
  have hx := isWeightedHomogeneous_X K (inward 1 3) 0
  have hy := isWeightedHomogeneous_X K (inward 1 3) 1
  rw [add_right_comm] at h
  have ht := lowest h ((hy.pow 4).add ((hx.C_mul l).mul hy))
    (((hy.pow 3).C_mul a).add (hx.C_mul k)) (((hy.pow 3).C_mul b).add (hx.C_mul t))
  have he := congrArg (plug 0 1) ht
  have hx₀ : pderiv 0 (x K) = 1 := by simp [x]
  have hx₁ : pderiv 1 (x K) = 0 := by simp [x]
  have hy₀ : pderiv 0 (y K) = 0 := by simp [y]
  have hy₁ : pderiv 1 (y K) = 1 := by simp [y]
  norm_num [jac,hx₀,hx₁,hy₀,hy₁,map_ofNat] at he
  linear_combination he

theorem Aligned.row [CharZero K] (h : Aligned G A B l J) :
    3*B.a*(A.t+l*A.a)-7*A.a*B.t = 0 := by
  have e := h.flat
  have ht := h.source
  simp [Quart.plane,Quart.poly,Cubic.plane,Cubic.poly,
    e.g₀,e.g₁,e.g₂,e.g₃,e.ab,e.ac,e.ad,e.bb,e.bc] at ht
  exact intersection_row ht

end J2.FourClusters
