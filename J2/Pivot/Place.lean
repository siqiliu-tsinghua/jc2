module

public import J2.Good.Valuation

/-! # A valued extension with an infinitesimal over the given constant field -/

@[expose] public section
noncomputable section
namespace J2.Pivot
open Polynomial

variable {K L : Type*} [Field K] [Field L]

structure Point (K L : Type*) [Field K] [Field L] where
  O : ValuationSubring L
  incl : K →+* O
  t : O
  tn : t ≠ 0
  small : O.valuation (t : L) < 1

theorem exists_point (i : Polynomial K →+* L) (hi : Function.Injective i) :
    Nonempty (Point K L) := by
  let T := i.rangeRestrict X
  have hn : Ideal.span ({T} : Set i.range) ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top]
    intro h
    obtain ⟨⟨_,p,rfl⟩,hp⟩ := isUnit_iff_exists_inv.mp h
    have he : i X*i p = 1 := congrArg Subtype.val hp
    exact not_isUnit_X (IsUnit.of_mul_eq_one _ (hi (by rw [map_mul,he,map_one])))
  obtain ⟨A,hA,hB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hn
  let j := i.codRestrict A (fun p => hA (show i p ∈ i.range from ⟨_,rfl⟩))
  refine ⟨A,j.comp C,j X,?_,?_⟩
  · intro he
    apply X_ne_zero (R := K)
    apply hi
    rw [map_zero]
    exact congrArg Subtype.val he
  exact A.mem_nonunits_iff.mp (hB ⟨T,Ideal.subset_span rfl,rfl⟩)

universe w

theorem over (K : Type w) [Field K] :
    ∃ (L : Type w) (_ : Field L) (_ : IsAlgClosed L), Nonempty (Point K L) := by
  let F := FractionRing (Polynomial K)
  let E := AlgebraicClosure F
  let j := algebraMap F E
  refine ⟨E,inferInstance,inferInstance,exists_point (j.comp (algebraMap (Polynomial K) F)) ?_⟩
  exact j.injective.comp (IsFractionRing.injective _ _)

namespace Point

variable (h : Point K L)

abbrev ν := h.O.valuation
abbrev e : L := h.t
abbrev r := h.ν h.e
abbrev ι : K →+* L := h.O.subtype.comp h.incl
abbrev ρ := IsLocalRing.residue h.O
abbrev κ := h.ρ.comp h.incl

theorem en : h.e ≠ 0 := fun he => h.tn (Subtype.ext he)
theorem rp : 0 < h.r := by
  rw [lt_iff_le_and_ne]
  exact ⟨zero_le,Ne.symm ((_root_.map_ne_zero h.ν).mpr h.en)⟩

theorem red : h.ρ h.t = 0 :=
  (IsLocalRing.residue_eq_zero_iff _).mpr ((h.O.valuation_lt_one_iff _).mpr h.small)

theorem val (a : h.O) (ha : h.ρ a ≠ 0) : h.ν (a : L) = 1 :=
  (h.O.valuation_eq_one_iff _).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp ha)

theorem constant {a : K} (ha : a ≠ 0) : h.ν (h.ι a) = 1 :=
  h.val (h.incl a) ((_root_.map_ne_zero h.κ).mpr ha)

end Point

end J2.Pivot
