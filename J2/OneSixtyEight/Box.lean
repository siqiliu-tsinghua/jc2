module

public import J2.OneSixtyEight.Input
public import J2.Poles.Lower

/-! # From the nonzero fourth coefficient to the two boxes -/

@[expose] public section
noncomputable section
namespace J2.OneSixtyEight.Seven
open Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
    {f : Polynomial K} {J : K}

namespace Data
variable (h : Data P Q R f J)
include h

open Polynomial in
omit [CharZero K] [IsAlgClosed K] in
theorem tall : Tall P 8 3 (f^2) := by
  have hd : (f^2).natDegree = 24 := by rw [natDegree_pow,h.degree]
  refine ⟨by decide,by decide,layer_border h.first (pow_ne_zero _ h.monic.ne_zero) _,
    ?_,by rw [hd]; decide⟩
  intro z
  rw [hd,order_pow h.monic.ne_zero]
  by_cases hz : z = 0
  · rw [hz,h.root]; decide
  have := h.small z hz
  omega

theorem outer : Guides P 8 Q 12 12 ∧ Poles.Sector P 24 8 := by
  obtain ⟨hg,ht⟩ := h.tall.outer (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 12)
    h.jn (by decide : (↑(17:ℕ):ℤ) = 8+12-3) h.equation
  refine ⟨hg,by decide,rfl,?_,?_⟩
  · have hh := h.table.monic.border_top
    rw [border_coeff] at hh
    exact MvPolynomial.mem_support_iff.mpr (hh.trans_ne one_ne_zero)
  intro w A hw hx ha hp z
  obtain ⟨_,h₂⟩ := ht hw hx ha hp z
  change (8:ℤ) ∣ 3*((faceCol w A P).rootMultiplicity z:ℤ) at h₂
  omega

theorem box (hn : entry R 4 23 ≠ 0) :
    ∃ U V S, Data U V S f J ∧ Bound (axis 0) U 8 ∧ Bound (axis 0) V 12 := by
  let A : Plane K → Prop := fun U => ∃ V S, Data U V S f J ∧ entry S 4 23 ≠ 0
  have h₁ : ∀ ⦃U⦄, A U → Poles.Diagonal U 24 8 5 := by
    rintro U ⟨V,S,g,hs⟩
    exact g.outer.2.diagonal g.table (by decide) g.reverse.single (by decide) hs
      (d := 61) (by decide) rfl rfl
  have h₂ : ∀ ⦃U l⦄ (z : K), A U → 0 < l → l ≤ 5 →
      A (subst (x K) (shiftY l z) U) := by
    rintro U l z ⟨V,S,g,hs⟩ hl hu
    exact ⟨_,_,⟨g.toData.shear hl hu z,g.root,g.small⟩,
      (Low.shear_entry (m := 24) g.table.low (by decide) l 4 z).trans_ne hs⟩
  obtain ⟨U,⟨V,S,g,_⟩,hp⟩ := Poles.Diagonal.lower A h₁ h₂
    (show A P from ⟨Q,R,h,hn⟩) (by decide : 1 ≤ 5) le_rfl h.table.first
  exact ⟨U,V,S,g,hp,g.outer.1.right (by decide) (by decide)
    g.outer.2.vertex (by decide) hp g.table.monic.bound⟩

end Data
end J2.OneSixtyEight.Seven
