module

public import J2.TwentyFour396.Outer
public import J2.TwentyFour396.Descent
import J2.Coefficients.Scale
import J2.Factors

/-! # The quadratic alternative at infinity -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open MvPolynomial Residue TwoRoots

variable {K : Type*} [Field K] {P : Plane K} {a z : K}

abbrev slant := dir 1 (-1)

def test (a z : K) := x K*(C (a⁻¹*(2*z))*y K+C a⁻¹*y K^2)-1

theorem test_down [CharZero K] (ha : a ≠ 0) (hz : z ≠ 0)
    (h : Bound slant (subst (x K) (test a z) P) 9) : Bound (dir 1 0) P 9 := by
  let Y := C (a⁻¹*(2*z))*y K+C a⁻¹*y K^2
  have hu : Bound slant (subst (x K) Y (scaleY Polynomial.X (center (-1) P))) 9 := by
    simpa only [scaleY,along_X,center,subst_subst,subst_x,subst_y,map_add,map_mul,map_sub,subst_C,
      map_neg,map_one,← sub_eq_add_neg,Y,test] using h
  have h₀ : Bound slant (x K-C 1*x K) (slant 0-1) := by simp [bound_zero]
  have h₁ : Bound slant (Y-C (a⁻¹*(2*z))*y K) (slant 1-1) := by
    rw [show Y-C (a⁻¹*(2*z))*y K = C a⁻¹*y K^2 by unfold Y; ring]
    exact ((bound_y K slant).pow 2).C_mul _
  have hb := diagonal_down one_ne_zero
    (mul_ne_zero (inv_ne_zero ha) (mul_ne_zero (by norm_num) hz)) h₀ h₁ hu
  have hc : Bound (dir 1 0) (center (-1) P) 9 := by
    intro m hm
    have hh : idx (m 0+m 1) (m 1) ∈ (scaleY Polynomial.X (center (-1) P)).support := by
      rw [mem_support_iff,← J2.entry,← slice_coeff,slice_scaleY,Polynomial.coeff_X_pow_mul,
        slice_coeff,J2.entry,idx_eta]
      exact mem_support_iff.mp hm
    have hv := hb _ hh
    rw [slant,wt_dir,idx_left,idx_right] at hv
    rw [wt_dir]
    omega
  have hv := hc.subst (bound_x K (dir 1 0)) ((bound_y K (dir 1 0)).add (bound_C _ 1))
  simpa [center,subst_subst] using hv

theorem test_adjust (ha : a ≠ 0) (z : K) :
    subst (x K) (test a z) (adjust a (-(z^2)/a) 0) = x K*(y K+C z)^2 := by
  have hc : (C a : Plane K)*C a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  simp only [adjust,test,map_mul,map_add,map_sub,map_pow,map_one,subst_C,subst_x,subst_y,
    div_eq_mul_inv,map_neg,map_zero,map_ofNat]
  linear_combination x K*(y K+C z)^2*hc

theorem double_formula {F : Type*} [Field F] (g : Span P 3) (hp : Bound (dir 2 1) P 81)
    (φ : K →+* F) {T E Z : F} (ht : T ≠ 0) (hz : Z ≠ 0)
    (he : φ a*(E+1-φ (-(z^2)/a)*T-φ 0*T^2) = T*Z^2) (μ : K) :
    atPair φ T E (panel a (-(z^2)/a) 0 μ 3 P) = φ μ * (T^9*((T/Z)^27 *
      atPair φ (Z/T) Z (reindex (dir 2 1) 81 1 P))) := by
  rw [g.at_panel φ ht (mul_ne_zero ht (pow_ne_zero _ hz)) he,
    at_reindex hp _ (div_ne_zero hz ht),dir_zero,dir_one,zpow_neg_one,inv_div,
    show T/Z*Z = T from div_mul_cancel₀ _ hz,
    show (Z/T)^(-(2:ℤ)) = T^3/(T*Z^2) by rw [zpow_neg]; norm_num; field_simp]
  norm_num [ht]
  left
  field_simp

theorem Span.double [CharZero K] (g : Span P 3) (ha : a ≠ 0)
    (hz : z ≠ 0) (hp : Bound (dir 2 1) P 81)
    (hq : Bound (inward 1 1) (center z (reindex (dir 2 1) 81 1 P)) (-27)) (μ : K) :
    Bound (dir 1 0) (panel a (-(z^2)/a) 0 μ 3 P) 9 := by
  let Z := y K+C z
  have hu : Top slant Z 0 := by
    rw [show Z = C z+y K by unfold Z; ring]
    exact t_add (top_C _ hz) (bound_y _ _) (by decide)
  have hx : Top slant (x K) 1 := t_x _
  have he := congrArg (embed K) (test_adjust ha z)
  rw [map_subst,adjust] at he
  simp only [map_mul,map_pow,map_add,map_sub,map_one,at_C,at_x,at_y] at he
  have hf := double_formula g hp (base K) (sx_ne K) ((map_ne_zero_iff _ (inj K)).mpr hu.nonzero)
    (a := a) (z := z) (E := embed K (test a z)) (by
      simpa only [Z,map_add] using he) μ
  have hh := RatBound.subst hq ((RatBound.of_poly hu.bound).div hx)
    (RatBound.of_poly (bound_y K slant))
  have hy : atPair (base K) (embed K Z/embed K (x K)) (embed K (y K)) (y K+C z) =
      embed K Z := by rw [map_add,at_y,at_C]; unfold Z; rw [map_add]; rfl
  rw [center,at_subst,at_x,hy] at hh
  apply test_down ha hz
  apply RatBound.poly
  rw [map_subst]
  change RatBound slant (atPair (base K) _ _ _) _
  rw [hf]
  exact (rat_base _ _).mul (((RatBound.of_poly hx.bound).pow 9).mul
    ((((RatBound.of_poly hx.bound).div hu).pow 27).mul hh))

theorem Far.cap [CharZero K] (g : Span P 3) (f : Far P) (ha : a ≠ 0) :
    ∃ h D : K, ∀ μ : K, Bound (dir 1 0) (panel a h D μ 3 P) 9 := by
  cases f with
  | cubic hp => exact ⟨0,0,g.cubic ha hp⟩
  | single z c hz hp => exact ⟨_,_,g.single ha hz hp⟩
  | double z hz hp hq => exact ⟨_,_,g.double ha hz hp hq⟩

end J2.TwentyFour396
