module

public import J2.SeventeenLink.Weight
public import J2.Poles.Rescale

/-! # Independent choices of unit positions on the inner and outer faces -/

@[expose] public section
noncomputable section
namespace J2.SeventeenLink
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D : K[X]} {m n i j k l : ℕ}

open Seventeen

omit [CharZero K] [IsAlgClosed K] in
theorem zoom_scaled (h : zoom 1 1 U = x K^m*P) (ht : t ≠ 0) (b : K) :
    zoom 1 1 (dilate t (t*b) ((t*b)^m)⁻¹ U) =
      x K^m*dilate t b (b^m)⁻¹ P := by
  have he : zoom 1 1 (dilate t (t*b) ((t*b)^m)⁻¹ U) =
      dilate t b ((t*b)^m)⁻¹ (zoom 1 1 U) := by
    simp [zoom,dilate,subst_subst,mul_assoc,mul_left_comm,mul_comm]
  rw [he,h,dilate,dilate,map_mul (subst _ _),map_pow (subst _ _),subst_x,
    mul_pow (MvPolynomial.C t),← mul_assoc,← mul_assoc,← map_pow,← map_mul,mul_pow t,mul_inv,
    mul_right_comm (t^m)⁻¹,inv_mul_cancel₀ (pow_ne_zero _ ht),one_mul]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem scaled_face (hb : b ≠ 0) (hu : border U ≠ 0) (hd : (border U).natDegree = m) :
    let T := dilate t b (b^n)⁻¹ U
    border T ≠ 0 ∧ (border T).natDegree = m ∧
    ∀ z : K, (border T).rootMultiplicity z = (border U).rootMultiplicity (b*z) := by
  simp only [border_dilate]
  have hh : Good.dilate b (border U) ≠ 0 := by
    intro he
    have hx := Good.coeff_dilate b (border U) m
    rw [he,coeff_zero,← hd,coeff_natDegree] at hx
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hu) (pow_ne_zero _ hb) hx.symm
  have hn := inv_ne_zero (pow_ne_zero n hb)
  refine ⟨mul_ne_zero (C_ne_zero.mpr hn) hh,?_,fun z => scaled_order_at hb hu z⟩
  rw [natDegree_C_mul hn,natDegree_comp,natDegree_C_mul hb,natDegree_X,mul_one,hd]

omit [CharZero K] [IsAlgClosed K] in
theorem normalize (h : Gap 27 1 21 27 3 U V P Q)
    (g : Marked 21 P Q f J) (hr : r ≠ 0) (h₂ : f.rootMultiplicity r = 2)
    (hw : w ≠ 0) (h₁₂ : (border U).rootMultiplicity w = 12) :
    ∃ U V P Q : Plane K, ∃ f J, Gap 27 1 21 27 3 U V P Q ∧ Marked 21 P Q f J ∧
      f.rootMultiplicity 1 = 2 ∧ (border U).rootMultiplicity 1 = 12 := by
  let t := w/r
  have ht := div_ne_zero hw hr
  have ht' : t*r = w := div_mul_cancel₀ w hr
  obtain ⟨j,hj⟩ := g.toFace.rescale_xy hr ht
  obtain ⟨hn,hd,ho⟩ := scaled_face (t := t) (n := 42) (mul_ne_zero ht hr) h.nonzero h.degree
  obtain ⟨j',hj',he⟩ := h.equation
  refine ⟨_,_,_,_,_,j,⟨h.left.dilate t (t*r) _,h.right.dilate t (t*r) _,hn,hd,?_,
    ⟨_,?_,localJac_dilate he _ _ _ _⟩,zoom_scaled h.first ht r,zoom_scaled h.second ht r⟩,
    ⟨hj,?_,?_,g.multiple⟩,?_,?_⟩
  · rw [ho,mul_zero,h.order]
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (inv_ne_zero (pow_ne_zero _ (mul_ne_zero ht hr))) (inv_ne_zero (pow_ne_zero _
        (mul_ne_zero ht hr)))) (mul_ne_zero ht hr)) hj') (pow_ne_zero _ ht)
  · rw [scaled_order_at hr g.monic.ne_zero,mul_zero,g.root]
  · intro z hz
    rw [scaled_order_at hr g.monic.ne_zero]
    exact g.light _ (mul_ne_zero hr hz)
  · rw [scaled_order_at hr g.monic.ne_zero,mul_one,h₂]
  rw [ho,mul_one,ht',h₁₂]

end J2.SeventeenLink
