module

public import J2.Basic
import J2.Good.Substitution
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! # Descent of polynomial automorphisms along a field extension -/

@[expose] public section

namespace J2

open Function MvPolynomial

variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]

/-- Substitution after extending coefficients is the scalar extension of the original
linear map. A field extension is faithfully flat, so it reflects bijectivity. -/
theorem isAuto_map_iff (P Q : Plane K) :
    IsAuto (map (algebraMap K L) P) (map (algebraMap K L) Q) ↔ IsAuto P Q := by
  let e := algebraTensorAlgEquiv (σ := Fin 2) K L
  let f := (subst P Q).toLinearMap
  let g := subst (map (algebraMap K L) P) (map (algebraMap K L) Q)
  have h : g ∘ e = e ∘ f.lTensor L := by
    funext z
    simp only [comp_apply]
    induction z using TensorProduct.inductionOn with
    | tmul a p => simp [e, f, g, Good.map_subst]
    | add a b ha hb => simp only [map_add, ha, hb]
  change Bijective g ↔ Bijective f
  rw [← Bijective.of_comp_iff g e.bijective, h, Bijective.of_comp_iff' e.bijective]
  exact Module.FaithfullyFlat.lTensor_bijective_iff_bijective K L f

/-- The same degree bound descends along any extension of fields. -/
theorem JC₂.of_extension {d : ℕ} (h : JC₂ d L) : JC₂ d K := by
  intro P Q hd hk
  let φ := algebraMap K L
  apply (isAuto_map_iff L P Q).mp
  apply h
  · simpa only [totalDegree, support_map_of_injective _ (algebraMap K L).injective] using hd
  · obtain ⟨c, hc, hj⟩ := hk
    refine ⟨φ c, (map_ne_zero φ).mpr hc, ?_⟩
    simpa only [jac, pderiv_map, map_sub, map_mul, map_C] using congrArg (map φ) hj

end J2
