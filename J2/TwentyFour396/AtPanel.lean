module

public import J2.TwentyFour396.Raw
public import J2.TwoRoots.Estimate
import J2.ThreeEightyFour.AtlasClear
import J2.Factors

/-! # Rational evaluation of the normalized small table -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open MvPolynomial Residue TwoRoots

variable {K F : Type*} [Field K] [Field F] {P Q : Plane K} {a h D μ c : K}
  {T E U : F} {w : Weight} {m n : ℤ}

theorem Span.at_panel (g : Span P 3) (φ : K →+* F) (ht : T ≠ 0)
    (hu : U ≠ 0) (he : φ a*(E+1-φ h*T-φ D*T^2) = U) (μ : K) :
    atPair φ T E (panel a h D μ 3 P) =
      φ μ * (T^9*((U/T^3)^27 * atPair φ (T^3/U) T P)) := by
  have hv : atPair φ T E (adjust a h D) = U := by
    simpa only [adjust,map_mul,map_add,map_sub,map_pow,map_one,at_C,at_x,at_y] using he
  rw [panel,map_mul,at_C,at_subst,at_x,hv,raw,
    ThreeEightyFour.Atlas.at_first g.bound _ ht,dir_zero,dir_one,neg_neg,zpow_one,
    show T^(-(3:ℤ))*U = U/T^3 by rw [zpow_neg]; norm_num; ring,
    reciprocal,at_reindex g.cap _ (div_ne_zero hu (pow_ne_zero 3 ht)),dir_zero,dir_one,
    zpow_neg_one,inv_div]
  norm_num

theorem at_panel_self (g : Span P 3) (hu : adjust a h D ≠ 0) (μ : K) :
    let T := embed K (x K)
    let U := embed K (adjust a h D)
    embed K (panel a h D μ 3 P) =
      base K μ * (T^9*((U/T^3)^27 * atPair (base K) (T^3/U) T P)) := by
  have he : base K a*(embed K (y K)+1-base K h*embed K (x K)-
      base K D*embed K (x K)^2) = embed K (adjust a h D) := by
    simp only [adjust,map_mul,map_sub,map_add,map_pow,map_one,base,RingHom.comp_apply]
  have hh := g.at_panel (base K) (sx_ne K) ((map_ne_zero_iff _ (inj K)).mpr hu) he μ
  rwa [show atPair (base K) (embed K (x K)) (embed K (y K)) = embed K from at_self _] at hh

theorem at_slide (φ : K →+* F) (a b : K) (X Y : F) (P : Plane K) :
    atPair φ X (Y-φ b*X-φ a) (center a (slide b P)) = atPair φ X Y P := by
  simp only [center,slide,shiftY,at_subst,at_x,at_y,map_add,map_mul,at_C,pow_one,
    sub_add_cancel]

theorem t_x (w : Weight) : Top w (x K) (w 0) :=
  top_of_homogeneous (isWeightedHomogeneous_X K w 0) (X_ne_zero _)

theorem t_y (w : Weight) : Top w (y K) (w 1) :=
  top_of_homogeneous (isWeightedHomogeneous_X K w 1) (X_ne_zero _)

theorem b_one (w : Weight) : Bound w (1 : Plane K) 0 :=
  bound_of_homogeneous (isWeightedHomogeneous_one K w)

theorem t_add (h : Top w P m) (h' : Bound w Q n) (hn : n < m) : Top w (P+Q) m := by
  refine ⟨h.bound.add (h'.mono hn.le),?_⟩
  rw [map_add,h'.face_zero hn,add_zero]
  exact h.ne

theorem rat_base (w : Weight) (c : K) : RatBound w (base K c) 0 :=
  RatBound.of_poly (bound_C _ _)

end J2.TwentyFour396
