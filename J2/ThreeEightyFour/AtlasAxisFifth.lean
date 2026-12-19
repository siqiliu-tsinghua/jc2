module

public import J2.ThreeEightyFour.AtlasQuarticHead
import J2.Local.Corrections

/-! # The nonzero fifth-degree term of the norm along the original axis -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}


theorem fifth_coeff (hz : z ≠ 0) (hv : v ≠ 0) (he : e ≠ 0) :
    ((C e*twig z v^5).comp (X-C z)).coeff 5 ≠ 0 := by
  have ht : (twig z v).comp (X-C z) = X*((X-C z)^2*(X-C v)) := by
    simp only [twig,mul_comp,pow_comp,add_comp,sub_comp,C_comp,X_comp,map_sub]
    ring
  rw [mul_comp,C_comp,pow_comp,ht,mul_pow,coeff_C_mul,coeff_X_pow_mul']
  simp [coeff_zero_eq_eval_zero,he,hz,hv]

theorem NormRows.fifth (h : NormRows N z v d) (hz : z ≠ 0) (hv : v ≠ 0)
    (ht : border T = X-C z) :
    (band axisFour (-48) (subst (x K) T N)).coeff 5 ≠ 0 := by
  obtain ⟨e,he,hg⟩ := h.total
  obtain ⟨R,hr⟩ := h.divides
  have hs : band (inward 0 1) (-28) N = C e*twig z v^5 := hg.row
  rw [hr,band_shift (bound_horizontal R) 28 (by decide)] at hs
  have hb : border R = C e*twig z v^5 := (border_eq_col R).trans hs
  rw [band_coeff (i := 28) _ (by decide) (by simp [axisFour,wt_inward]),
    ← band_coeff (ω := inward 0 1) (A := -28) _ (by decide) (by simp [wt_inward]),
    hr,map_mul,map_pow,subst_x,band_shift (bound_horizontal _) 28 (by decide)]
  change (col (face _ _ _)).coeff 5 ≠ 0
  rw [← border_eq_col,border_subst,hb,ht]
  exact fifth_coeff hz hv he

theorem axis_five (hs : Bound axisFour S (-8)) (hu : Bound axisFour U (-7))
    (hv : Bound axisFour V (-7)) (he : U^2-S*V = x K^9*D) :
    Bound axisFour D (-5) ∧ (band axisFour (-7) U).natDegree = 0 ∧
      (band axisFour (-5) D).natDegree = 0 := by
  have hh := (hu.pow 2).sub ((hs.mul hv).mono (by decide))
  rw [he] at hh
  have hd : Bound axisFour D (-5) := strip_x hh (by decide)
  have hm := congrArg (band axisFour (-14)) he
  rw [map_sub,band_lower (hs.mul hv) (by decide),sub_zero,
    band_power hu 2 (by decide),band_shift hd 9 (by decide)] at hm
  have hl : (band axisFour (-5) D).natDegree ≤ 1 := by
    apply band_le
    intro m _ hm
    rw [wt_inward] at hm
    omega
  have ht := congrArg natDegree hm
  rw [natDegree_pow] at ht
  exact ⟨hd,by omega,by omega⟩

end J2.ThreeEightyFour.Atlas
