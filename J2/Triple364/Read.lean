module

public import J2.Triple364.Bend

/-! # The weight bound in the two folded coordinates -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open MvPolynomial Residue IntegralAxis TwoRoots
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}

open Cover

theorem fifth (h : Bound (dir 1 1) P n) (g : Grid P 3 4 n) (W : Plane K) :
    atPair (base K) (((X₀ K)^5)⁻¹^4) (((X₀ K)^5)⁻¹*embed K W) (chart 4 n P) =
      ((X₀ K)^5)⁻¹^n * embed K (subst (x K^5) W P) := by
  have hx := pow_ne_zero 5 (sx_ne K)
  have he := congrArg (atPair (base K) ((X₀ K)^5)⁻¹ (((X₀ K)^5)⁻¹*embed K W))
    (stretch g (by decide))
  rw [inflateX,at_subst,map_pow,at_x,at_y,at_reindex h _ (inv_ne_zero hx),
    dir_zero,dir_one,zpow_neg_one,inv_inv,mul_inv_cancel_left₀ hx,zpow_natCast] at he
  rw [he,map_subst,map_pow]

theorem read (h : Bound (dir 1 1) P n) (g : Grid P 3 4 n)
    (hv : X₀ K * embed K V +
      atPair (base K) (((X₀ K)^5)⁻¹*embed K W) (X₀ K * embed K V)
        (along R) = ((X₀ K)^5)⁻¹^4) :
    readRat (dir 5 (-1)) (fold R (chart 4 n P)) (embed K W) (embed K V) =
      ((X₀ K)^5)⁻¹^n * embed K (subst (x K^5) W P) := by
  rw [readRat,dir_zero,dir_one,zpow_neg,neg_neg,zpow_one,show
    embed K (x K)^(5:ℤ) = (X₀ K)^5 from rfl,fold,at_subst,at_x,map_add,at_y,hv,fifth h g]

theorem bound [CharZero K] (hu : u ≠ 0)
    (h : Bound (dir 1 1) P (↑(e*13:ℕ))) (g : Grid P 3 4 (e*13))
    (ht : Bound (inward 21 5) (near t B D L (center u P)) (-((21:ℤ)*(e*3:ℕ)))) :
    Bound (dir 5 (-1)) (fold (quartic u t B D L) (chart 4 (e*13) P)) (↑(2*e:ℕ)) := by
  obtain ⟨V,hV,hv⟩ := point_value hu t B D L
  have hW : border (point u t B D L) = Polynomial.C u := by simp [point,border_x]
  rw [show (21:ℤ)*↑(e*3:ℕ) = ↑(21*(e*3):ℕ) by simp] at ht
  let A := reindex (inward ↑(21:ℕ) ↑(5:ℕ)) (-↑(21*(e*3):ℕ)) 1 (near t B D L (center u P))
  have he : subst (x K^5) (point u t B D L) P = x K^(21*(e*3))*A := by
    unfold A
    rw [← zoom_eq (a := 21) (b := 5) ht,zoom,near,center]
    simp only [point,subst_subst,subst_x,subst_y,subst_C,map_add,map_mul,map_pow]
    congr 2; ring
  refine OnAxis.bound (by decide) hu (mul_ne_zero (by norm_num) (inv_ne_zero hu))
    (hW ▸ OnAxis.poly _) (hV ▸ OnAxis.poly V) (p := border A) ?_
  rw [read h g hv,he,map_mul,map_pow,inv_pow,zpow_natCast,← pow_mul]
  have hx := sx_ne K
  convert OnAxis.poly A using 1
  unfold X₀
  rw [show 5*(e*13) = 2*e+21*(e*3) by omega,pow_add]
  field_simp

end J2.Triple364
