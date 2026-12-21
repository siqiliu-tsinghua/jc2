module

public import J2.TwentyFour396.Rays
public import J2.TwentyFour396.Finite

/-! # Reversal and translation by the polynomial part of the common centre -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial TwoRoots Residue

variable {K : Type*} [Field K] {P Q : Plane K} {a β r d l v h D : K}

def translated (L : K[X]) (Q : Plane K) :=
  subst (x K+vertical L) (y K) (reindex (dir 1 0) 9 1 Q)

theorem scaled_cap (hp : Bound (dir 1 0) P 9) :
    Bound (dir 1 0) (turned (scaled 3 P)) 9 := by
  apply bound_of_coeffX
  intro i hi
  rw [turned_row]
  apply Bound.slice_zero _ hi
  intro m hm
  obtain ⟨u,hu,rfl⟩ := reindex_hit hm
  rw [wt_axis,idx_right]
  simpa [wt_dir] using hp u hu

theorem pivot_polynomial (d l v : K) :
    let Y := embed K (y K)
    let W := embed K (x K)
    let X := pivot (base K d) (base K l) (base K v) Y W
    embed K (x K+vertical (shift d l v)) = X*Y^3 := by
  have hn := (map_ne_zero_iff _ (inj K)).mpr (show y K ≠ 0 from MvPolynomial.X_ne_zero _)
  simp only [shift,pivot,map_add,map_mul,map_pow,vertical_C,vertical_X,base,RingHom.comp_apply]
  field_simp
  ring

private theorem transform_eq {F : Type*} [Field F] (φ : K →+* F) {Y X : F}
    (hy : Y ≠ 0) (hx : X ≠ 0) (hp : Bound heavy P (-21)) (hb : Bound (dir 1 0) P 9) :
    atPair φ (X*Y^3) Y (reindex (dir 1 0) 9 1 (turned (scaled 3 P))) =
      Y^6 * (X^9*atPair φ X⁻¹ Y P) := by
  have hs := congrArg (atPair φ (X*Y^3)⁻¹ Y) (scaled_eq hp)
  rw [at_subst,map_mul,at_x,map_pow,at_y,map_mul,map_pow,at_y,
    show (X*Y^3)⁻¹*Y^3 = X⁻¹ by field_simp] at hs
  rw [at_reindex (scaled_cap hb) _ (mul_ne_zero hx (pow_ne_zero _ hy)),dir_zero,dir_one,
    zpow_neg_one,neg_zero,zpow_zero,one_mul,hs,show (9:ℤ) = ↑(9:ℕ) from rfl,zpow_natCast]
  ring

theorem translated_bound (g : Span (center β (slide r P)) 3)
    (hp : Box P 3) (ha : a ≠ 0) (hd : d ≠ 0) (hb : 1+β*d = 0)
    (hr : r = a*d*l) (hc : d^2*(l+v) = l*(d*(h-2*l)+D))
    (μ : K) (hq : Q = panel a h D μ 3 (center β (slide r P)))
    (hu : Bound heavy Q (-21)) (hv : Bound (dir 1 0) Q 9) :
    Bound (dir 0 1) (translated (shift d l v) (turned (scaled 3 Q))) 6 := by
  have hy : RatTop (dir 0 1) (embed K (y K)) 1 := RatTop.poly (t_y _)
  have hw : RatBound (dir 0 1) (embed K (x K)) 0 := RatBound.of_poly (bound_x _ _)
  obtain ⟨hx,_,_⟩ := finite_centre hy hw hd hb hr hc
  have ht := finite_bound g hp ha hd hb hr hc hy hw μ
  apply RatBound.poly
  rw [translated,map_subst,pivot_polynomial,transform_eq (base K) hy.ne hx.ne hu hv,hq]
  exact (hy.bound.pow 6).mul ht

end J2.TwentyFour396
