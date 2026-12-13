module

public import J2.Approx.Root
public import J2.Poles.Five
public import J2.Residue.Equality

/-! # Translating a normalized full column and preserving its clock -/

@[expose] public section
noncomputable section
namespace J2
open Residue

variable {K : Type*} [Field K] {P Q R : Plane K} {f S : Polynomial K} {J : K}
  {r s D c B γ k l : ℕ}

open Polynomial in
theorem Clock.translate_one (h : Clock c D f S 1) (a : K) :
    Clock c D (f.comp (X+C a)) (S.comp (X+C a)) 1 := by
  refine ⟨h.pos,h.den,mt (comp_X_add_C_eq_zero_iff (t := a)).mp h.nz,one_ne_zero,?_⟩
  have hh := congrArg (fun A : Polynomial K => A.comp (X+C a)) h.eqn
  simp only [sub_comp,mul_comp,natCast_comp,C_comp] at hh
  simpa [derivative_comp] using hh

namespace Poles.Data
variable (h : Data r s D c B γ P Q R f J)
include h

open Polynomial in
theorem translate (a : K) :
    Data r s D c B γ (center a P) (center a Q) (center a R) (f.comp (X+C a)) J := by
  refine ⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic.comp (monic_X_add_C _) (by simp),
    ?_,?_,?_,?_,h.jn,h.centered _,?_⟩
  · rw [natDegree_comp,natDegree_X_add_C,mul_one,h.degree]
  · obtain ⟨T,hT⟩ := h.clock
    exact ⟨_,hT.translate_one a⟩
  · rw [border_center,h.first,pow_comp]
  · rw [border_center,h.second,pow_comp]
  · simpa only [center,shiftY,pow_zero,mul_one] using h.table.shear (Nat.zero_le γ) a

open MvPolynomial in
theorem shear (hl : 0 < l) (hu : l ≤ γ) (a : K) :
    Data r s D c B γ (subst (x K) (shiftY l a) P) (subst (x K) (shiftY l a) Q)
      (subst (x K) (shiftY l a) R) f J := by
  refine ⟨h.left,h.right,h.coprime,h.dp,h.bound,h.monic,h.degree,h.clock,
    ?_,?_,h.jn,?_,h.table.shear hu a⟩
  · rw [border_shear P hl,h.first]
  · rw [border_shear Q hl,h.second]
  · rw [localJac_subst_y,h.equation]; simp [shiftY,x,y]

theorem at_zero (hz : f.rootMultiplicity 0 = k) (hk : D < c*k) : Chart P Q r s D c k := by
  have he : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  simpa only [he,AlgHom.id_apply] using h.chart hz hk

end Poles.Data
end J2
