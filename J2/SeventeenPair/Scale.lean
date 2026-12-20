module

public import J2.SeventeenPair.Moments
public import J2.SeventeenLink.Scale

/-! # Rescale the two levels of the quadratic substitution -/

@[expose] public section
noncomputable section
namespace J2.SeventeenPair
open Polynomial Residue Poles SeventeenLink

variable {K : Type*} [Field K] {P Q H L T R U V W A B : Plane K} {z a b c d e w u v r s p q t J : K}
    {f g S G F M N D Z Y : K[X]} {m n i j k l : ℕ}

theorem zoom_scaled_twice (h : zoom 1 1 U = x K^m*ramify 2 P) (ht : t ≠ 0) (b : K) :
    zoom 1 1 (dilate t (t*b) ((t*b)^m)⁻¹ U) =
      x K^m*ramify 2 (dilate (t^2) b (b^m)⁻¹ P) := by
  rw [zoom_scaled h ht]
  simp [dilate,ramify,zoom,subst_subst,mul_pow]

theorem normalize (h : Gap 33 1 21 33 5 U V (ramify 2 P) (ramify 2 Q))
    (g : Seventeen.Marked 21 P Q f J) (hr : r ≠ 0) (h₂ : f.rootMultiplicity r = 2)
    (hw : w ≠ 0) (h₁ : (border U).rootMultiplicity w = 12)
    (h₃ : (border U).rootMultiplicity (-w) = 12) :
    ∃ U V P Q : Plane K, ∃ f J, Frame U V P Q ∧ Seventeen.Marked 21 P Q f J ∧
      f.rootMultiplicity 1 = 2 := by
  let t := w/r
  have ht := div_ne_zero hw hr
  have ht' : t*r = w := div_mul_cancel₀ w hr
  obtain ⟨j,hj⟩ := g.toFace.rescale_xy hr (pow_ne_zero 2 ht)
  obtain ⟨hn,hd,ho⟩ := scaled_face (t := t) (n := 42) (mul_ne_zero ht hr) h.nonzero h.degree
  obtain ⟨j',hj',he⟩ := h.equation
  refine ⟨_,_,_,_,_,j,⟨⟨h.left.dilate t (t*r) _,h.right.dilate t (t*r) _,hn,hd,?_,
    ⟨_,?_,localJac_dilate he _ _ _ _⟩,zoom_scaled_twice h.first ht r,
    zoom_scaled_twice h.second ht r⟩,?_,?_⟩,⟨hj,?_,?_,g.multiple⟩,?_⟩
  · rw [ho,mul_zero,h.order]
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (inv_ne_zero (pow_ne_zero _ (mul_ne_zero ht hr))) (inv_ne_zero (pow_ne_zero _
        (mul_ne_zero ht hr)))) (mul_ne_zero ht hr)) hj') (pow_ne_zero _ ht)
  · rw [ho,mul_one,ht',h₁]
  · rw [ho,mul_neg_one,ht',h₃]
  · rw [scaled_order_at hr g.monic.ne_zero,mul_zero,g.root]
  · intro z hz
    rw [scaled_order_at hr g.monic.ne_zero]
    exact g.light _ (mul_ne_zero hr hz)
  rw [scaled_order_at hr g.monic.ne_zero,mul_one,h₂]

end J2.SeventeenPair
