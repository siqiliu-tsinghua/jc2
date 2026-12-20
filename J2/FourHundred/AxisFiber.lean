module

public import J2.FourHundred.AxisMoments
public import J2.Local.Corrections
import J2.Residue.Terminal

/-! # The finite axis has coprime derivatives and a controlled projection -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {z J v : K}
    {f p q : K[X]} {m n i j N a b : ℕ}

def Image (m : ℕ) (P : Plane K) (f : K[X]) : Prop :=
  ∃ U, zoom 10 1 P = x K^m*U ∧ border U = f

theorem Image.mul (h : Image m P p) (g : Image n Q q) : Image (m+n) (P*Q) (p*q) := by
  obtain ⟨U,hu,rfl⟩ := h
  obtain ⟨V,hv,rfl⟩ := g
  exact ⟨U*V,by rw [map_mul,hu,hv,pow_add,mul_mul_mul_comm],map_mul ..⟩

theorem Image.pow (h : Image m P p) (i : ℕ) : Image (i*m) (P^i) (p^i) := by
  obtain ⟨U,hu,rfl⟩ := h
  exact ⟨U^i,by rw [map_pow,hu,mul_pow,mul_comm i,pow_mul],map_pow ..⟩

theorem Image.sub (h : Image m P p) (g : Image m Q q) : Image m (P-Q) (p-q) := by
  obtain ⟨U,hu,rfl⟩ := h
  obtain ⟨V,hv,rfl⟩ := g
  exact ⟨U-V,by rw [map_sub,hu,hv,mul_sub],map_sub ..⟩

theorem Image.scale (h : Image m P p) (t : K) : Image m (MvPolynomial.C t*P) (C t*p) := by
  obtain ⟨U,hu,rfl⟩ := h
  exact ⟨MvPolynomial.C t*U,by rw [map_mul,hu,zoom,subst_C,mul_left_comm],
    by rw [map_mul,border_C]⟩

theorem Image.strip (h : Image (m+1) (x K*P) p) : Image m P p := by
  obtain ⟨U,hu,rfl⟩ := h
  refine ⟨U,mul_left_cancel₀ (show x K ≠ 0 from MvPolynomial.X_ne_zero _) ?_,rfl⟩
  rw [map_mul,show zoom 10 1 (x K) = x K by simp [zoom],pow_succ',mul_assoc] at hu
  exact hu

theorem Image.degree (h : Image m P p) : p.natDegree*10 ≤ m := by
  obtain ⟨U,hu,rfl⟩ := h
  by_contra! hl
  have hn : border U ≠ 0 := by intro hh; rw [hh,natDegree_zero] at hl; omega
  have he := congrArg (fun W => slice W (border U).natDegree) hu
  rw [slice_zoom,slice_x_pow_mul] at he
  have hh := X_pow_dvd_iff.mp (dvd_mul_right (X^(10*(border U).natDegree)) (expand K 1 (slice P (border U).natDegree)))
    m (by omega : m < 10*(border U).natDegree)
  rw [he,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero,slice_border,
    coeff_natDegree] at hh
  exact leadingCoeff_ne_zero.mpr hn hh

structure Fiber (P Q : Plane K) (z J : K) (p q : K[X]) : Prop extends
    Face 3 5 30 9 10 P Q (pair z) J where
  mark : (pair z).rootMultiplicity z = 7
  rowP : Image 90 P p
  rowQ : Image 150 Q q
  gaps : Gaps p q
  regular : IsCoprime (derivative p) (derivative q)

open MvPolynomial in
theorem regular (h : localJac 0 0 P Q = MvPolynomial.C J*x K) (hn : J ≠ 0) :
    IsCoprime (derivative (border P)) (derivative (border Q)) := by
  have he : pderiv 1 P*pderiv 0 Q-pderiv 0 P*pderiv 1 Q = MvPolynomial.C J := by
    apply mul_left_cancel₀ (show x K ≠ 0 from MvPolynomial.X_ne_zero _)
    simp only [localJac,radial,Int.cast_zero,zero_mul,zero_sub] at h
    linear_combination h
  have hw := congrArg border he
  rw [map_sub,map_mul,map_mul,border_dy,border_dy,border_C] at hw
  refine ⟨Polynomial.C J⁻¹*border (pderiv 0 Q),-Polynomial.C J⁻¹*border (pderiv 0 P),?_⟩
  have hJ : Polynomial.C J⁻¹*Polynomial.C J = (1:K[X]) := by
    rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  linear_combination Polynomial.C J⁻¹*hw + hJ

theorem WeightData.fiber [IsAlgClosed K] (g : WeightData P Q G z J p q) :
    ∃ r s, Fiber (translateY p P) (translateY p Q) z J r s := by
  have h := g.toFace.move g.low
  have he := inward_source g.lightP g.lightQ h.equation
  refine ⟨_,_,h,g.far,⟨_,zoom_row (a := 10) (b := 1) (m := 9) g.lightP,rfl⟩,
    ⟨_,zoom_row (a := 10) (b := 1) (m := 15) g.lightQ,rfl⟩,g.gaps,regular ?_ h.jn⟩
  norm_num at he
  exact he

end J2.FourHundred.Axis
