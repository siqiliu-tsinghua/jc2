module

public import J2.Single21.Prefix

/-! # Regularity of the common inverse substitution on both outputs -/

@[expose] public section
noncomputable section
namespace J2.Single21
open MvPolynomial Residue Cover TwoRoots

variable {K : Type*} [Field K] {P : Plane K} {a t b u v w : K} {m : ℕ}

def inner (a t : K) (P : Plane K) := move t (center a P)

theorem inner_bound (h : Level (dir 1 1) P m) (a t : K) :
    Bound ordinary (inner a t P) m := by
  have hh : Bound ordinary P m := by
    rw [show dir 1 1 = ordinary by funext i; simp [dir,ordinary]] at h
    simpa [Level,ordinary] using h
  exact (hh.subst (bound_x _ _) (bound_center (by decide) a)).subst
    (bound_x _ _) (bound_shiftY (by decide) t)

theorem evaluated (h : Bound ordinary (inner a t P) m) {X U Z : RatPlane K} (hn : U ≠ 0)
    (he : (1+base K a*U+base K t*X)*U+base K b*X^2 = X^4*Z) :
    atPair (base K) X U (turn m (inner a t P)) =
      U^m * atPair (base K) (X*U⁻¹) (X^4*(Z*(U⁻¹)^2)) (subst (x K) (shiftY 2 (-b)) P) := by
  have ht := Parabolic.turn_at h (base K) (X/U) (s := U⁻¹) (inv_ne_zero hn)
  rw [inv_inv,inv_pow,inv_inv,div_inv_eq_mul,div_mul_cancel₀ _ hn] at ht
  rw [ht,inner,move,center,at_subst,at_subst,at_subst]
  simp only [shiftY,map_add,map_mul,map_pow,map_neg,at_C,at_x,at_y,pow_one,div_eq_mul_inv]
  congr 3
  field_simp
  linear_combination he

theorem integral (h : TwentyEightEnd.Side 4 1 m b P)
    (hc : Coefficients u v b w) (hu : a*u = -1) (hv : a*v+t = 0) :
    x K^m ∣ subst (x K) (ray u v b w) (turn m (inner a t P)) := by
  let U := ray u v b w
  obtain ⟨Z,hZ⟩ := hc.regular hu hv
  have hU : OnAxis (embed K U) (Polynomial.C u) := ray_border u v b w ▸ OnAxis.poly U
  have hn := hU.ne (Polynomial.C_ne_zero.mpr hc.un)
  have ht := congrArg (embed K) hZ
  simp only [map_add,map_one,map_mul,map_pow] at ht
  have he := evaluated (inner_bound h.top a t) hn (Z := embed K Z) (X := embed K (x K)) ht
  have hf : OnAxis (embed K U)⁻¹ (border (C u⁻¹ : Plane K)) := by rw [border_C]; exact hU.inv hc.un
  have hg : OnAxis (embed K Z*((embed K U)⁻¹)^2) (border (Z*(C u⁻¹)^2)) := by
    rw [map_mul,map_pow]
    exact (OnAxis.poly Z).mul (hf.pow 2)
  have hr := OnAxis.probe h.low hf hg
  simp only [readRat,inward_zero,inward_one,neg_neg,zpow_ofNat,zpow_neg,zpow_natCast]
    at hr
  have hs := hr.mul (hU.pow m)
  have hi := hs.integral (P := subst (x K) U (turn m (inner a t P))) (n := m) (by
    rw [map_subst,he]
    have := sx_ne K
    field_simp)
  obtain ⟨Q,hQ⟩ := hi
  refine ⟨Q,inj K ?_⟩
  rw [map_subst,he,map_mul,map_pow,hQ]
  have := sx_ne K
  field_simp

theorem light [CharZero K] (h : TwentyEightEnd.Side 4 1 m b P)
    (hc : Coefficients u v b w) (hu : a*u = -1) (hv : a*v+t = 0) :
    Bound (inward 4 1) (slide (cubic u v b w) (turn m (inner a t P))) (-(m:ℤ)) := by
  have hs : zoom 4 1 (slide (cubic u v b w) (turn m (inner a t P))) =
      subst (x K) (ray u v b w) (turn m (inner a t P)) := by
    rw [zoom,slide,subst_subst,subst_x,pow_one,map_add,subst_y,
      subst_of_pderiv_one_zero (offset u v b w).partial]
    rfl
  simpa using Sixfold.weight (show x K^m ∣ zoom 4 1 (slide (cubic u v b w)
    (turn m (inner a t P))) by rw [hs]; exact integral h hc hu hv) (by decide)

end J2.Single21
