module

public import J2.IntegralAxis.Fold

/-! # Evaluating a covered chart after ramifying the first parameter -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open Residue TwoRoots

theorem chart_at_power {K : Type*} [Field K] {P : Plane K} {p n : ℕ}
    (d : ℕ) (ht : 0 < p)
    (hp : Bound (dir 1 1) P n) (hg : Grid P (p-1) p n) (W : Plane K) :
    atPair (base K) (((X₀ K)⁻¹^d)^p) ((X₀ K)⁻¹^d*embed K W) (chart p n P) =
      ((X₀ K)⁻¹^d)^n * embed K (subst (x K^d) W P) := by
  have hx := pow_ne_zero d (sx_ne K)
  have he := congrArg (atPair (base K) ((X₀ K)⁻¹^d) ((X₀ K)⁻¹^d*embed K W))
    (stretch hg ht)
  rw [inflateX,at_subst,map_pow,at_x,at_y,at_reindex hp _ (pow_ne_zero d (inv_ne_zero (sx_ne K))),
    dir_zero,dir_one,zpow_neg_one,inv_pow,inv_inv,mul_inv_cancel_left₀ hx,zpow_natCast] at he
  rw [inv_pow,he,map_subst,map_pow]

end J2.IntegralAxis
