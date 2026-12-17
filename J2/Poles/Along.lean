module

public import J2.Poles.Translate

/-! # Carrying a full table through the integral shifts preceding a tie -/

@[expose] public section
noncomputable section
namespace J2.Poles.Data

variable {K : Type*} [Field K] {P Q R U V : Plane K} {F : Polynomial K} {J : K}
    {r s D c B γ k : ℕ}

theorem along (h : Data r s D c B γ P Q R F J) (path : Shifts r s c k P Q U V)
    (hc : c ≤ γ+1) : ∃ T, Data r s D c B γ U V T F J := by
  induction path with
  | refl => exact ⟨_,h⟩
  | push _ t hi _ _ ih =>
    obtain ⟨T,ht⟩ := ih
    exact ⟨_,ht.shear t.ap (by omega) _⟩

end J2.Poles.Data
