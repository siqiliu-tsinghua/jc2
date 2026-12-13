module

public import J2.ThreeFives.Ray

/-! # Recovering both supporting lines and their intersection -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open MvPolynomial Residue Cover TwoRoots

variable {K : Type*} [Field K] {P Q T U V : Plane K} {E F e r s i j : ℕ} {z t L d J : K}
    {a c : K}

def sector (e : ℕ) (d z t : K) (P : Plane K) :=
  skew (slope z) (offset z t) (chart (e*8) d P)

structure Triangle (U : Plane K) (e : ℕ) : Prop where
  degree : Bound ordinary U (↑(e*8:ℕ))
  last : Bound (dir 2 (-1)) U e
  edge : entry U (e*3) (e*5) ≠ 0

namespace Corner
variable (h : Corner P e L d z t)
include h

theorem read_ray (hz : z ≠ 0) :
    (X₀ K)^(e:ℤ) * readRat (dir 2 (-1)) (sector e d z t P) (up d z t) (down d z t) =
      embed K (reindex (inward 3 2) (-(↑(e*15:ℕ):ℤ)) 1 (near z t P)) := by
  have hx : X₀ K ≠ 0 := sx_ne K
  have hr := ray_ne hz t
  have ha : X₀ K^2 ≠ 0 := pow_ne_zero _ hx
  have hc := zoom_eq (a := 3) (b := 2) h.tie
  rw [zoom_ray] at hc
  have he := congrArg (embed K) hc
  rw [map_subst,map_pow,map_mul,map_pow] at he
  rw [readRat,sector,skew,at_subst,line,map_add,map_add,map_mul,at_y,at_C,at_C,at_x,
    dir_one,dir_zero,neg_neg,zpow_one,ray_line hz,h.chart_at _ (inv_ne_zero (mul_ne_zero ha hr)),
    ray_time hz,h.old_at _ (inv_ne_zero ha),inv_inv,inv_inv,inv_mul_cancel_left₀ ha]
  change X₀ K^(e:ℤ) * (((X₀ K^2)⁻¹)^(e*8)*atPair (base K) (X₀ K^2) (R z t) P) = _
  change atPair (base K) (X₀ K^2) (R z t) P = X₀ K^(e*15)*
    embed K (reindex (inward 3 2) (-(↑(e*15:ℕ):ℤ)) 1 (near z t P)) at he
  rw [he,zpow_natCast,inv_pow,← pow_mul,← mul_assoc,← mul_assoc]
  rw [mul_right_comm (X₀ K^e),← pow_add,show e+e*15 = 2*(e*8) by omega,mul_inv_cancel₀ (pow_ne_zero _ hx),
    one_mul]

theorem tip :
    (border (reindex (inward 3 2) (-(↑(e*15:ℕ):ℤ)) 1 (near z t P))).coeff (e*5) ≠ 0 := by
  have hh := entry_zoom 3 (by decide : 0 < 2) (near z t P) 0 (e*5)
  rw [zoom_eq (a := 3) (b := 2) h.tie,show 2*0+3*(e*5) = 0+e*15 by omega,
    ← slice_coeff,slice_x_pow_mul,Polynomial.coeff_X_pow_mul,slice_coeff,entry,entry,
    ← border_coeff,← border_coeff,near,border_shear _ (by decide : 0 < 1)] at hh
  intro he
  have hh' := hh.symm.trans he
  rw [← h.start.ord] at hh'
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr h.start.ne hh'

theorem triangle [CharZero K] (hz : z ≠ 0) : Triangle (sector e d z t P) e := by
  have hh := OnAxis.poly (reindex (inward 3 2) (-(↑(e*15:ℕ):ℤ)) 1 (near z t P))
  rw [← h.read_ray hz] at hh
  have h₁ := top_up d z t
  have h₂ := top_down hz d t
  have hb : -3*slope z*z ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (slope_ne hz)) hz
  have hc := OnAxis.bound (by decide) (pow_ne_zero 2 hz) hb h₁ h₂ hh
  have he := OnAxis.leading hc (by decide) h₁ h₂ hh (i := e*3) (j := e*5)
    (by rw [wt_idx,dir_zero,dir_one]; omega)
  refine ⟨skew_degree _ _ h.degree,hc,?_⟩
  intro hn
  exact h.tip (by rw [he,hn,zero_mul,zero_mul])

end Corner

end J2.ThreeFives
