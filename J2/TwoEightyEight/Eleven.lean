module

public import J2.TwoForty.Twelfth

/-! # Elevenfold crossings with a residual factor of degree seven -/

@[expose] public section
noncomputable section
namespace J2.TwoEightyEight
open Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}

theorem sixteenth (h : Branch P Q H z 72 3 4 51 18 3 1 3 2 11)
    (w : Normal P Q 3 4 54 18) : False := by
  obtain ⟨U,V,f,W,J,g,hp,ho⟩ := principal_of_orders h w rfl (n := 9) rfl (.inl (by decide))
  refine TwoForty.Wide.impossible ⟨g,by decide,by decide,?_⟩ hp
  intro t ht
  rw [ho]
  exact h.other_orders (by decide) (by decide +kernel) _ (by simpa using ht)

end J2.TwoEightyEight
