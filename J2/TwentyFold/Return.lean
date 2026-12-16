module

public import J2.TwentyFold.Horizon
public import J2.TwentyFold.Source

/-! # Bounding the inverted output by returning to the original polynomial pair -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open MvPolynomial TwoRoots Residue Poles

variable {K : Type*} [Field K] {P Q U V W : Plane K} {A B H R T : Polynomial K}
    {a b c d e j u v z w : K} {i k l m n r : ℕ}

def pre (z u a : K) :=
  subst (x K) (y K+C z+x K*C u+C a*x K^2)

local notation "ω" => dir 1 0
local notation "ξ" => embed K (x K)

theorem turn_at (p : Band r P) {t : RatPlane K} (ht : t ≠ 0) :
    atPair (base K) ξ t (turn r P) =
      t^(27*r)*atPair (base K) t⁻¹ (t⁻¹*ξ) P := by
  rw [turn,at_subst,at_y,at_x,at_reindex p.high _ ht,dir_zero,dir_one,
    zpow_neg_one,zpow_natCast]

theorem stage_at (p : Band r P) (c u a : K) :
    embed K (translate (offset c u a) (stage r P)) =
      ξ^r*atPair (base K) ξ (embed K (denom c u a)/ξ^3) (turn r P) := by
  rw [translate,map_subst,stage,at_reindex p.bound _ (sx_ne K),mixed_zero,mixed_one,
    neg_neg,zpow_one,zpow_natCast,zpow_neg,zpow_ofNat,← denom,div_eq_mul_inv,mul_comm (embed K _)]

theorem returns (p : Band r (pre z u a P))
    (ho : Bound (inward 4 1) P (-(↑(27*r:ℕ):ℤ))) (h : z*c = -1) :
    Bound ω (translate (offset c u a) (stage r (pre z u a P))) r := by
  have hc : c ≠ 0 := right_ne_zero_of_mul (h.trans_ne (by simp))
  have hv := denom_top hc u a
  have hx := sx_ne K
  let t := embed K (denom c u a)/ξ^3
  have ht : t ≠ 0 := div_ne_zero ((map_ne_zero_iff _ (inj K)).mpr hv.nonzero) (pow_ne_zero _ hx)
  have ht' : RatBound ω t 1 := by
    have h₁ := (top_of_homogeneous (isWeightedHomogeneous_X K ω 0)
      (X_ne_zero _ : x K ≠ 0)).pow 3
    have h₂ := (RatBound.of_poly hv.bound).div h₁
    rw [map_pow] at h₂
    exact h₂
  have hi : t⁻¹ = coord c u a := inv_div ..
  obtain ⟨hf,hg⟩ := return_bound h u a
  have hb := RatBound.subst ho hf hg
  apply RatBound.poly
  rw [stage_at p,turn_at p ht,pre,at_subst,at_x,map_add,map_add,map_add,at_y,at_C,
    map_mul,at_x,at_C,map_mul,at_C,map_pow,at_x,hi,
    show coord c u a*ξ+base K z+coord c u a*base K u =
      base K z + coord c u a*(ξ+base K u) by ring]
  exact (((RatBound.of_poly (bound_x K ω)).pow r).mul ((ht'.pow (27*r)).mul hb)).mono
    (by rw [dir_zero]; omega)

theorem pre_band (h₁ : Bound (dir 1 1) (subst (x K) (shiftY 2 a) P) (↑(27*r:ℕ)))
    (h₂ : Bound (inward 4 3) (subst (x K) (shiftY 1 u) (center z P)) (-(↑(80*r:ℕ):ℤ)))
    (ht : entry (center z P) 0 (20*r) ≠ 0) :
    Band r (pre z u a P) := by
  have he : pre z u a P =
      subst (x K) (y K+C z+x K*C u) (subst (x K) (shiftY 2 a) P) := by
    simp [pre,subst_subst,shiftY]
  have hf : pre z u a P =
      subst (x K) (shiftY 2 a) (subst (x K) (shiftY 1 u) (center z P)) := by
    rw [pre,center,shiftY,shiftY,subst_subst,subst_subst]
    simp only [map_add,map_mul,subst_x,subst_y,subst_C,pow_one]
    ring_nf
  constructor
  · rw [he]
    exact h₁.subst (bound_x K _)
      ((bound_center (by decide) _).add (((bound_x K _).mul (bound_C _ _)).mono (by decide)))
  · rw [hf]
    exact h₂.subst (bound_x K _) (bound_shiftY (by decide) _)
  rw [entry,← border_coeff,hf,border_subst,border_subst]
  simp only [shiftY,map_add,border_y,map_mul,border_C,map_pow,border_x,zero_pow (by decide : 2 ≠ 0),
    pow_one,mul_zero,add_zero,Polynomial.comp_X,border_coeff]
  exact ht

theorem whole [CharZero K] (hj : j ≠ 0) (hz : z ≠ 0)
    (h : localJac 54 81 P Q = C j*x K^132)
    (hp : Bound (inward 4 1) P (-54)) (hq : Bound (inward 4 1) Q (-81))
    (pa : Bound (dir 1 1) (subst (x K) (shiftY 2 a) P) 54)
    (qa : Bound (dir 1 1) (subst (x K) (shiftY 2 a) Q) 81)
    (pb : Bound (inward 4 3) (subst (x K) (shiftY 1 u) (center z P)) (-160))
    (qb : Bound (inward 4 3) (subst (x K) (shiftY 1 u) (center z Q)) (-240))
    (pt : entry (center z P) 0 40 ≠ 0) (qt : entry (center z Q) 0 60 ≠ 0) : False := by
  have p := pre_band (r := 2) pa pb pt
  have q := pre_band (r := 3) qa qb qt
  have he : localJac 54 81 (pre z u a P) (pre z u a Q) = C j*x K^132 := by
    rw [pre,localJac_subst_y,h]
    simp [x,y]
  have hc : z*(-z⁻¹) = -1 := by rw [mul_neg,mul_inv_cancel₀ hz]
  exact exclude p q he hj (neg_ne_zero.mpr (inv_ne_zero hz))
    (returns p hp hc) (returns q hq hc)

end J2.TwentyFold
