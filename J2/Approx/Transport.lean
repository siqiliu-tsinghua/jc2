module

public import J2.Approx.Root

/-! # Simultaneous transport of all polynomial expressions along a path -/

@[expose] public section
noncomputable section
namespace J2
open Residue

variable {K : Type*} [Field K] {P Q U V : Plane K} {r s c k : ℕ}

/-- The whole path acts on the two columns and any lifted root and error
by the same homomorphism, which is the identity on the border. -/
theorem Shifts.transport (h : Shifts r s c k P Q U V) :
    ∃ φ : Plane K →ₐ[K] Plane K, φ P = U ∧ φ Q = V ∧ φ (x K) = x K ∧
      ∀ A, border (φ A) = border A := by
  induction h with
  | refl => exact ⟨AlgHom.id _ _,rfl,rfl,rfl,fun _ => rfl⟩
  | @push _ _ _ a z _ t _ _ _ ih =>
    obtain ⟨φ,hp,hq,hx,hb⟩ := ih
    refine ⟨(subst (x K) (shiftY a z)).comp φ,?_,?_,?_,?_⟩
    · rw [AlgHom.comp_apply,hp]
    · rw [AlgHom.comp_apply,hq]
    · rw [AlgHom.comp_apply,hx,subst_x]
    intro A
    rw [AlgHom.comp_apply,border_shear _ t.ap,hb]

end J2
