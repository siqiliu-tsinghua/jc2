module

public import J2.Axis378.Arc

/-! # The 3:1 filtration on the folded pair -/

@[expose] public section
noncomputable section
namespace J2.Axis378
open Residue Poles
open scoped Classical

open IntegralAxis IntegralThree TwoRoots MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T : Plane K} {f g A B R : Polynomial K}
    {z a b c d u v w J : K} {i j m n k e : ℕ}

open Cover

theorem value (hp : Bound (dir 1 1) P n) (hg : Grid P 3 4 n) (W : Plane K) :
    atPair (base K) (((X₀ K)⁻¹^3)^4) ((X₀ K)⁻¹^3*embed K W) (chart 4 n P) =
      ((X₀ K)⁻¹^3)^n * embed K (subst (x K^3) W P) := by
  have hx := pow_ne_zero 3 (sx_ne K)
  have he := congrArg (atPair (base K) ((X₀ K)⁻¹^3) ((X₀ K)⁻¹^3*embed K W))
    (stretch hg (by decide))
  rw [inflateX,at_subst,map_pow,at_x,at_y,at_reindex hp _ (pow_ne_zero 3 (inv_ne_zero (sx_ne K))),
    dir_zero,dir_one,zpow_neg_one,inv_pow,inv_inv,mul_inv_cancel_left₀ hx,zpow_natCast] at he
  rw [inv_pow,he,map_subst,map_pow]

theorem ramified (F : Plane K) (A : Polynomial K) :
    subst (x K^3) F (along A) = along (Polynomial.expand K 3 A) := by
  induction A using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | monomial i c => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp

theorem weight (hp : Level (dir 1 1) P n) (hg : Grid P 3 4 n)
    (ha : A.eval 0 ≠ 0) (hb : b ≠ 0)
    (hv : border V = Polynomial.C b*Polynomial.X)
    (hr : (X₀ K)⁻¹*embed K V + Ψ A ((X₀ K)⁻¹*embed K V) (along R) = ((X₀ K)⁻¹^3)^4)
    (he : 3*n = m+e) (ht : Bound (inward 11 3) (translateY A P) (-(m:ℤ))) :
    Bound (dir 3 1) (fold R (chart 4 n P)) e := by
  have hh := zoom_eq (a := 11) (b := 3) ht
  let U := reindex (inward 11 3) (-(m:ℤ)) 1 (translateY A P)
  have hu : subst (x K^3) (point A) P = x K^m*U := by
    simpa only [U,Nat.cast_ofNat,zoom,translateY,subst_subst,map_add,subst_y,ramified,point,arc,subst_x]
      using hh
  refine OnAxis.bound (by decide) ha hb ((head_of_point A) ▸ OnAxis.poly (point A))
    (hv ▸ OnAxis.poly V) (p := border U) ?_
  have hd : embed K (x K)^(-(3:ℤ)) = (X₀ K)⁻¹^3 := by
    rw [zpow_neg,inv_pow]; rfl
  unfold Ψ at hr
  rw [readRat,dir_zero,dir_one,hd,zpow_neg_one,fold,at_subst,at_x,map_add,at_y,hr,
    value (by simpa [Level] using hp) hg,hu,map_mul,map_pow,← pow_mul,he,pow_add,zpow_natCast]
  convert OnAxis.poly U using 1
  unfold X₀
  have hx := sx_ne K
  rw [inv_pow,inv_pow]
  field_simp

end J2.Axis378
