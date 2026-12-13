module

public import J2.OneSixtyFive.SevenOuter

/-! # A bound of nine on the horizontal degree -/

@[expose] public section
noncomputable section
namespace J2.OneSixtyFive.Seven

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q R : Plane K} {f : Polynomial K} {J : K}

namespace Ready
variable (h : Ready P Q R f J)
include h

theorem box : ∃ U V S, Ready U V S f J ∧ Bound (axis 0) U 9 ∧ Bound (axis 0) V 15 := by
  let A : Plane K → Prop := fun U => ∃ V S, Ready U V S f J
  have h₁ : ∀ ⦃U⦄, A U → Poles.Diagonal U 27 9 4 := by
    rintro _ ⟨_,_,g⟩
    exact g.diagonal
  have h₂ : ∀ ⦃U l⦄ (z : K), A U → 0 < l → l ≤ 4 →
      A (subst (x K) (shiftY l z) U) := by
    rintro _ _ z ⟨_,_,g⟩ hl hu
    exact ⟨_,g.shear hl hu z⟩
  obtain ⟨U,⟨V,S,g⟩,hp⟩ := Poles.Diagonal.lower A h₁ h₂
    (show A P from ⟨Q,R,h⟩) (by decide : 1 ≤ 4) le_rfl h.table.first
  exact ⟨U,V,S,g,hp,g.outer.1.right (by decide) (by decide)
    g.vertex (by decide) hp g.table.monic.bound⟩

end Ready
end J2.OneSixtyFive.Seven
