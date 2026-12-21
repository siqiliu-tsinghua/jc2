module

public import J2.TwentyFour396.Centre

/-! # The finite-axis bound after the choice of common centre -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open TwoRoots Residue

variable {K : Type*} [Field K] {P : Plane K} {a β r d l v h D : K}
    {Y W : RatPlane K} {w : Weight}

theorem finite_value {F : Type*} [Field F]
    (g : Span (center β (slide r P)) 3) (φ : K →+* F) {X t : F} (hx : X ≠ 0)
    (ht : t ≠ 0) (Y : F) (he : t = φ a*X*axial (φ h) (φ D) Y X) (μ : K) :
    let Z := axial (φ h) (φ D) Y X
    X^9*atPair φ X⁻¹ Y (panel a h D μ 3 (center β (slide r P))) =
      φ μ*(t^27*atPair φ t⁻¹ ((φ a*(1+φ β*X)*Z+φ r)*t⁻¹) P) := by
  have hu : φ a*(Y+1-φ h*X⁻¹-φ D*(X⁻¹)^2) = t*(X⁻¹)^3 := by
    rw [he,axial]; field_simp
  have hv : (φ a*(1+φ β*X)*axial (φ h) (φ D) Y X+φ r)*t⁻¹-φ r*t⁻¹-φ β = X⁻¹ := by
    field_simp
    rw [he]
    ring
  dsimp only
  rw [g.at_panel φ (inv_ne_zero hx) (mul_ne_zero ht (pow_ne_zero _ (inv_ne_zero hx))) hu,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (inv_ne_zero hx)),
    show (X⁻¹)^3/(t*(X⁻¹)^3) = t⁻¹ by field_simp,
    ← at_slide φ β r t⁻¹ ((φ a*(1+φ β*X)*axial (φ h) (φ D) Y X+φ r)*t⁻¹) P,hv]
  field_simp

theorem finite_bound (g : Span (center β (slide r P)) 3)
    (hp : Box P 3) (ha : a ≠ 0) (hd : d ≠ 0) (hb : 1+β*d = 0)
    (hr : r = a*d*l) (hc : d^2*(l+v) = l*(d*(h-2*l)+D))
    (hy : RatTop w Y 1) (hw : RatBound w W 0) (μ : K) :
    let X := pivot (base K d) (base K l) (base K v) Y W
    RatBound w (X^9*atPair (base K) X⁻¹ Y (panel a h D μ 3 (center β (slide r P)))) 0 := by
  obtain ⟨hx,hz,hv⟩ := finite_centre hy hw hd hb hr hc
  have ht := ((RatTop.scalar w ha).mul hx).mul hz
  have ht' := ht.inverse
  dsimp only
  rw [finite_value g (base K) hx.ne ht.ne Y rfl]
  exact (rat_base _ _).mul ((ht.bound.pow 27).mul (RatBound.subst hp.finite ht'
    (hv.mul ht')))

end J2.TwentyFour396
