module

public import J2.Poles.Rescale
public import J2.Poles.PrincipalBound

/-! # Scaling the vertical variable of a polynomial-residue column -/

@[expose] public section
noncomputable section
namespace J2.Poles
open Polynomial Residue

variable {K : Type*} [Field K] {P Q : Plane K} {f W : Polynomial K} {J b : K}
    {m r s c D B k n : ℕ}

theorem scaled_slice (P : Plane K) (b a : K) (m : ℕ) :
    slice (dilate 1 b a P) m = C (a*b^m)*slice P m := by
  ext i
  rw [slice_coeff,entry_dilate,one_pow,one_mul,coeff_C_mul,slice_coeff]

theorem fixed_slice (P : Plane K) (hb : b ≠ 0) (m : ℕ) :
    slice (dilate 1 b (b^m)⁻¹ P) m = slice P m := by
  rw [scaled_slice,inv_mul_cancel₀ (pow_ne_zero _ hb),map_one,one_mul]

theorem scale_poly (h : Poly P Q m W) (hb : b ≠ 0) (d : K) :
    Poly (dilate 1 b (b^m)⁻¹ P) (dilate 1 b d Q) m (C (d*b^(m-1))*W) := by
  obtain ⟨A,R,ha,hr,he⟩ := h.data
  obtain ⟨L,hl⟩ := hr.data
  refine ⟨h.height.dilate _ _ _,by rw [fixed_slice P hb,h.origin],
    A,dilate 1 b d R,ha,⟨hr.low.dilate _ _ _,dilate 1 b (b^m*d) L,?_⟩,?_⟩
  · rw [scale_product (inv_mul_cancel_left₀ (pow_ne_zero _ hb) d)]
    simp only [dilate,map_one,one_mul]
    have hh := congrArg (subst (x K) (MvPolynomial.C b*y K)) hl
    rw [map_mul,subst_along,map_add] at hh
    linear_combination MvPolynomial.C d*hh
  rw [scaled_slice,he,fixed_slice P hb]
  ring

theorem Principal.rescale (h : Principal r s D c B k n P Q f W J) (hb : b ≠ 0) :
    ∃ W' : Polynomial K, ∃ j : K, Principal r s D c B k n
      (dilate 1 b (b^(r*B))⁻¹ P) (dilate 1 b (b^(s*B))⁻¹ Q) (scaled b B f) W' j := by
  obtain ⟨S,hS⟩ := h.clock
  refine ⟨_,_,scaled_monic hb h.deg h.monic,scaled_degree hb h.deg,
    by rw [scaled_order_at hb h.monic.ne_zero,mul_zero,h.root],⟨_,scaled_clock hb hS B⟩,
    scaled_border h.first b B,scaled_border h.second b B,?_,localJac_dilate h.equation 1 b _ _,
    h.bound,h.pos,scale_poly h.poly hb _,by rw [fixed_slice P hb,h.top],h.secondHeight.dilate _ _ _⟩
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (inv_ne_zero (pow_ne_zero _ hb)) (inv_ne_zero (pow_ne_zero _ hb))) hb) h.jn)
    (pow_ne_zero _ one_ne_zero)

end J2.Poles
