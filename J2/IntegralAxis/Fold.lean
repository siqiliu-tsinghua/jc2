module

public import J2.IntegralAxis.Chart
public import J2.Cover.RationalProbe

/-! # Reading an integral terminal slope in the folded coordinates -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis
open MvPolynomial Residue Cover TwoRoots

variable {K : Type*} [Field K] {P Q F G : Plane K} {R : Polynomial K}
  {e n p E : ℕ} {J : K}

/-- The arguments of the folded pair are y and v, with t = v + R(y). -/
def fold (R : Polynomial K) (P : Plane K) := subst (y K+along R) (x K) P

theorem fold_source (R : Polynomial K) (h : jac P Q = C J*x K^n) :
    jac (fold R P) (fold R Q) = C (-J)*(y K+along R)^n := by
  rw [fold,fold,jac_subst,h,map_mul,map_pow,subst_C,subst_x]
  simp [jac,x,y,along_dy]

theorem Rim.folded (h : Rim P n e) (R : Polynomial K) :
    Bound (axis 1) (fold R P) n ∧
    entry (fold R P) e n ≠ 0 ∧ (∀ j, entry (fold R P) j n ≠ 0 → j = e) := by
  have hb : Bound (axis 1) (subst (y K) (x K) P) n :=
    h.bound.subst (bound_y K _) (bound_x K _)
  have he : slice (fold R P) n = coeffX P n := by
    simpa [fold,moveY,subst_subst,sub_eq_add_neg,coeffX] using hb.slice_moveY (-R)
  have hh (j : ℕ) : entry (fold R P) j n = entry P n j := by
    rw [← slice_coeff,he,coeffX_coeff]
  refine ⟨h.bound.subst ((bound_y K _).add ((along_bound R).mono (by decide))) (bound_x K _),
    by rw [hh]; exact h.high,?_⟩
  intro j hj
  rw [hh] at hj
  exact h.only _ hj

abbrev X₀ (K : Type*) [Field K] := embed K (x K)

/-- Evaluation at t = X⁻ᵖ recovers the given covered table. -/
theorem chart_at (h : Bound (dir 1 1) P E) (g : Grid P (p-1) p E)
    (hp : 0 < p) (W : Plane K) :
    atPair (base K) ((X₀ K)⁻¹^p) ((X₀ K)⁻¹*embed K W) (chart p E P) =
      (X₀ K)⁻¹^E * embed K (subst (x K) W P) := by
  have hx := sx_ne K
  have he := congrArg (atPair (base K) (X₀ K)⁻¹ ((X₀ K)⁻¹*embed K W)) (stretch g hp)
  rw [inflateX,at_subst,map_pow,at_x,at_y,at_reindex h _ (inv_ne_zero hx),
    dir_zero,dir_one,zpow_neg_one,inv_inv,mul_inv_cancel_left₀ hx,zpow_natCast] at he
  rw [he,map_subst]

theorem read_chart (h : Bound (dir 1 1) P E) (g : Grid P (p-1) p E)
    (hp : 0 < p) {V W : Plane K}
    (hv : embed K V + atPair (base K) ((X₀ K)⁻¹*embed K W) (embed K V) (along R) =
      (X₀ K)⁻¹^p) :
    readRat (axis 0) (fold R (chart p E P)) (embed K W) (embed K V) =
      (X₀ K)⁻¹^E * embed K (subst (x K) W P) := by
  rw [readRat,show axis 0 0 = 1 by decide,show axis 0 1 = 0 by decide,neg_zero,
    zpow_zero,one_mul,zpow_neg_one,fold,at_subst,at_x,map_add,at_y,hv,chart_at h g hp]

theorem fold_bound (h : Bound (dir 1 1) P E) (g : Grid P (p-1) p E)
    (hp : 0 < p) {V W : Plane K} {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hw : border W = Polynomial.C a)
    (hz : border V = Polynomial.C b*Polynomial.X)
    (hv : embed K V + atPair (base K) ((X₀ K)⁻¹*embed K W) (embed K V) (along R) =
      (X₀ K)⁻¹^p) (he : E = n+e)
    (ht : ∃ U : Plane K, subst (x K) W P = x K^n*U) :
    Bound (axis 0) (fold R (chart p E P)) e := by
  obtain ⟨U,hU⟩ := ht
  refine OnAxis.bound (by decide) ha hb (hw ▸ OnAxis.poly W) (hz ▸ OnAxis.poly V)
    (p := border U) ?_
  rw [read_chart h g hp hv,zpow_natCast,hU,map_mul,map_pow,he,pow_add]
  convert OnAxis.poly U using 1
  unfold X₀
  have hx := sx_ne K
  rw [inv_pow,inv_pow]
  field_simp

end J2.IntegralAxis
