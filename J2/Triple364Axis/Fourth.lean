module

public import J2.Triple364Axis.Read

/-! # Excluding the triple location on the mixed 364 face -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}

variable [IsAlgClosed K]

theorem fourth (g : Branch P Q H z 91 3 4 63 28 7 3 7 4 3) : False := by
  obtain ⟨_,_,_,_,_,_,h,ha⟩ := input g (Or.inl rfl)
  exact h.no_triple (by rw [h.orders_four]; decide) ha

end J2.Triple364Axis
