module

public import J2.TwoFiftyTwo.DoubleCover.Model
public import J2.OneNinetySix.Scale

/-! # Scaling the ninefold branch in the two reciprocal coordinates -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.DoubleCover
open MvPolynomial OneNinetySix

variable {K : Type*} [Field K] {P Q : Plane K} {a b c d v t D E J : K}

theorem Model.scale (g : Model P Q c d t D E J) {u : K} (hu : u ≠ 0) (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    Model (dilate u v a P) (dilate u v b Q) (c*u^3/v) (d*u^2/v) (t*u^4/v)
      (D*u^8/v^2) (E*u^9/v^2) (a*b*v^3*u^4*J) := by
  refine ⟨g.left.scale u hv ha,g.right.scale u hv hb,
    g.low.dilate _ _ _,g.high.dilate _ _ _,by simp [entry_dilate,ha,hv,g.corner],
    by simp [ha,hb,hv,hu,g.jn],by simp [g.en,hu,hv],?_⟩
  have hd : subst (C u*x K) (C v*y K) (drift t c d) =
      C v*drift (t*u^4/v) (c*u^3/v) (d*u^2/v) := by
    simp only [drift,map_add,map_sub,map_mul,map_pow,subst_x,subst_y,subst_C]
    rw [mul_add,mul_add,mul_sub,← mul_assoc,← map_mul,mul_div_cancel₀ _ hv,
      ← mul_assoc,← map_mul,mul_div_cancel₀ _ hv,← mul_assoc,← map_mul,mul_div_cancel₀ _ hv]
    simp only [map_mul,map_pow]
    ring
  rw [localJac_dilate_eq,g.source]
  simp only [map_mul,map_add,map_pow,subst_C,subst_x,hd]
  have hD : C v^2*C (D*u^8/v^2) = (C D*C u^8 : Plane K) := by
    rw [← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero 2 hv),map_mul,map_pow]
  have hE : C v^2*C (E*u^9/v^2) = (C E*C u^9 : Plane K) := by
    rw [← map_pow,← map_mul,mul_div_cancel₀ _ (pow_ne_zero 2 hv),map_mul,map_pow]
  linear_combination -C a*C b*C v*C J*C u^4*x K^4*x K^8*hD - C a*C b*C v*C J*C u^4*x K^4*x K^9*hE

structure UnitPair (P Q : Plane K) (c d t D E J : K) : Prop extends Model P Q c d t D E J where
  p : entry P 0 6 = 1
  q : entry Q 0 9 = 1

theorem Model.monic (g : Model P Q c d t D E J) :
    ∃ (U V : Plane K) (j : K), UnitPair U V c d t D E j := by
  have ha := inv_ne_zero g.left.lead
  have hb := inv_ne_zero g.right.lead
  have ht := g.scale one_ne_zero one_ne_zero ha hb
  simp only [one_pow,mul_one,div_one] at ht
  refine ⟨_,_,_,ht,?_,?_⟩
  · simp [entry_dilate,g.left.lead]
  · simp [entry_dilate,g.right.lead]

theorem UnitPair.scale (g : UnitPair P Q c d t D E J) {u : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ j, UnitPair (dilate u v (v^6)⁻¹ P) (dilate u v (v^9)⁻¹ Q)
      (c*u^3/v) (d*u^2/v) (t*u^4/v) (D*u^8/v^2) (E*u^9/v^2) j := by
  have ht := g.toModel.scale hu hv (inv_ne_zero (pow_ne_zero 6 hv)) (inv_ne_zero (pow_ne_zero 9 hv))
  refine ⟨_,ht,?_,?_⟩
  · simp [entry_dilate,g.p,hv]
  · simp [entry_dilate,g.q,hv]

end J2.TwoFiftyTwo.DoubleCover
