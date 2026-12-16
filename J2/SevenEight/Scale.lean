module

public import J2.SevenEight.Edge
public import J2.TwoSeven.Corner

/-! # Independent dilations of the two coordinates of the triangular table -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open MvPolynomial Residue IntegralAxis TwoRoots

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}
    {u v w d r s : K}

theorem Wing.scale (h : Wing e P) (r : K) (hs : s ≠ 0) :
    Wing e (dilate r s⁻¹ (s^e) P) := by
  refine ⟨h.degree.dilate _ _ _,?_,?_,?_⟩
  · rw [entry_dilate,h.top,pow_zero,one_mul,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hs),mul_one]
  · intro i j hlt
    rw [entry_dilate,h.low _ _ hlt,mul_zero]
  rw [entry_dilate,h.clean,mul_zero]

theorem path_scale (u v w r : K) (hs : s ≠ 0) :
    subst (C r*x K) (C s⁻¹*y K) (moveY (bend u v w)) =
      C s⁻¹*moveY (bend (u*r^2*s) (v*r^3*s) (w*r^4*s)) := by
  simp only [moveY,bend,map_add,map_sub,map_mul,map_pow,along_C,along_X,
    subst_x,subst_C,subst_y]
  have h : C s⁻¹*C s = (1:Plane K) := by rw [← map_mul,inv_mul_cancel₀ hs,map_one]
  linear_combination (C u*C r^2*x K^2+C v*C r^3*x K^3+C w*C r^4*x K^4)*h

theorem Frame.scale (h : Frame P Q a u v w b c t) (r : K) (hs : s ≠ 0) :
    Frame (dilate r s⁻¹ (s^7) P) (dilate r s⁻¹ (s^8) Q) (s^11*a)
      (u*r^2*s) (v*r^3*s) (w*r^4*s) (b*r^8*s^13) (c*r^12*s^14) (t*r^13*s^14) := by
  refine ⟨h.left.scale r hs,h.right.scale r hs,?_,?_,?_,?_⟩
  · rw [entry_dilate,h.shear,mul_zero]
  · rw [entry_dilate,entry_dilate,h.mid]
    field_simp
  · rw [entry_dilate,entry_dilate,h.base]
    field_simp
  rw [localJac_dilate_eq,h.eqn,source]
  simp only [map_add,map_mul,map_pow,subst_C,subst_x,path_scale _ _ _ _ hs]
  have hu : C (s^7*s^8*s⁻¹) = (C s:Plane K)^14 := by
    rw [← map_pow]; congr 1; field_simp
  have hv : (C s:Plane K)*C s⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hs,map_one]
  simp only [source,map_mul,map_pow] at hu ⊢
  rw [hu]
  generalize moveY (bend (u*r^2*s) (v*r^3*s) (w*r^4*s)) = Z
  linear_combination
    ((C s)^11*C a*Z^3*((C s*C s⁻¹)^2+C s*C s⁻¹+1)+C b*C r^8*(C s)^13*x K^8*Z)*hv

theorem Frame.change (h : Frame P Q a u v w b c t) (hs : s ≠ 0) :
    Frame (dilate 1 s⁻¹ (s^7) P) (dilate 1 s⁻¹ (s^8) Q) (s^11*a)
      (u*s) (v*s) (w*s) (b*s^13) (c*s^14) (t*s^14) := by
  simpa using h.scale 1 hs

theorem Frame.weighted (h : Frame P Q a u v w b c t) (r : K) :
    Frame (dilate r 1 1 P) (dilate r 1 1 Q) a
      (u*r^2) (v*r^3) (w*r^4) (b*r^8) (c*r^12) (t*r^13) := by
  simpa using h.scale r one_ne_zero

end J2.SevenEight
