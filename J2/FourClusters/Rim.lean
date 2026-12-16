module

public import J2.FourClusters.Physical

/-! # Inner and outer amplitudes and the translation that removes the horizontal linear term -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


open GD (Agree)
open MvPolynomial (pderiv)

variable {ζ μ η : Fin 4 → K[X]} {ξ : Fin 4 → K}

theorem Quartic.rim (q : Quartic U ζ μ) :
    border U = X^4+C (entry U 0 1)*X := by
  ext j
  rw [coeff_add,coeff_X_pow,coeff_C_mul,coeff_X]
  by_cases hj : j = 4
  · rw [hj,q.monic.border_top]; norm_num
  by_cases hj' : j = 1
  · rw [hj',border_coeff]; norm_num; rfl
  rw [ite_eq_right (by omega),ite_eq_right (Ne.symm hj'),mul_zero,add_zero,border_coeff]
  by_contra hn
  have := q.band.bound_grid hn
  omega

theorem Quartic.outer (q : Quartic U ζ μ) (h : Family P Q J ξ ζ μ) :
    ξ 1^3 = -entry U 0 1 := by
  have he := X_pow_dvd_iff.mp (q.fits 1) 0 (by decide)
  rw [coeff_zero_eq_eval_zero,atCurve_border,(h.points 1).zero,q.rim] at he
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow] at he
  apply mul_left_cancel₀ (h.outer (by decide : (1:Fin 4) ≠ 0))
  linear_combination he

theorem Quartic.slope_zero (q : Quartic U ζ μ) (h : Family P Q J ξ ζ μ) :
    (atCurve (ζ 0) (pderiv 1 U)).eval 0 = entry U 0 1 := by
  rw [atCurve_border,(h.points 0).zero,h.origin,border_dy,q.rim]
  simp [derivative_pow]

theorem Quartic.slope_outer (q : Quartic U ζ μ) (h : Family P Q J ξ ζ μ) :
    (atCurve (ζ 1) (pderiv 1 U)).eval 0 = -3*entry U 0 1 := by
  rw [atCurve_border,(h.points 1).zero,border_dy,q.rim]
  simp [derivative_pow,q.outer h]
  ring

theorem shear_flat (hu : entry U 0 1 ≠ 0) :
    entry (shear (-entry U 1 0/entry U 0 1) U) 1 0 = 0 := by
  rw [← coeffX_coeff,shear,translateY_first (by simp),coeff_add,coeffX_coeff,
    coeff_C_mul,coeff_derivative,border_coeff]
  simp
  change entry U 1 0 + -entry U 1 0 / entry U 0 1 * entry U 0 1 = 0
  rw [div_mul_cancel₀ _ hu,add_neg_cancel]

structure Pair (J l i o k r : K) : Prop where
  ln : l ≠ 0
  jn : J ≠ 0
  values : ∃ v, Amplitude J (-3*v) (l*k) i ∧ Amplitude J v (-3*l*r) o

theorem Pair.inside {k r : K} (p : Pair J l a b k r) : a ≠ 0 := by
  obtain ⟨_,h,_⟩ := p.values
  exact right_ne_zero_of_mul (h.jac.trans_ne (neg_ne_zero.mpr p.jn))

theorem Pair.outside {k r : K} (p : Pair J l a b k r) : b ≠ 0 := by
  obtain ⟨_,_,h⟩ := p.values
  exact right_ne_zero_of_mul (h.jac.trans_ne (neg_ne_zero.mpr p.jn))

theorem Pair.scale {k r : K} (p : Pair J l a b k r) : k*a = -3*r*b := by
  obtain ⟨_,h,g⟩ := p.values
  apply mul_left_cancel₀ p.ln
  linear_combination h.jac-g.jac

theorem Quartic.pair (q : Quartic U ζ μ) (h : Family P Q J ξ ζ μ) (hn : J ≠ 0)
    (hi : Contact J (mass ζ μ) ((μ 0).eval 0) (atCurve (ζ 0) (pderiv 1 U))
      (atCurve (ζ 0) V) (atCurve (ζ 0) W))
    (ho : Contact J (mass ζ μ) ((μ 1).eval 0) (atCurve (ζ 1) (pderiv 1 U))
      (atCurve (ζ 1) V) (atCurve (ζ 1) W)) :
    Pair J (entry U 0 1) ((border W).eval 0) ((border W).eval (ξ 1))
      ((border V).eval 0) ((border V).eval (ξ 1)) := by
  have hu : entry U 0 1 ≠ 0 := fun he => (pow_ne_zero 3
    (h.outer (by decide : (1:Fin 4) ≠ 0))) (by rw [q.outer h,he,neg_zero])
  have he : (μ 0).eval 0 = -3*(μ 1).eval 0 := by
    have hs := hi.slope.trans ho.slope.symm
    rw [q.slope_zero h,q.slope_outer h] at hs
    apply mul_left_cancel₀ hu
    linear_combination hs
  refine ⟨hu,hn,(μ 1).eval 0,?_,?_⟩
  · have ht := hi.law
    rwa [he,q.slope_zero h,atCurve_border,atCurve_border,(h.points 0).zero,h.origin] at ht
  have ht := ho.law
  rwa [q.slope_outer h,atCurve_border,atCurve_border,(h.points 1).zero] at ht

end J2.FourClusters
