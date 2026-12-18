module

public import J2.Fourteen345.Pole
public import J2.Residue.Ceiling
public import J2.ThreeSeventySeven.Rows

/-! # The isolated fourteenfold pole on a row with three further roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeSeventySeven
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}

theorem fourteen (g : Routed P Q H z 4 5 60 15 42 15 3 1 3 2 14 ⟨42,3,[]⟩) : False := by
  obtain ⟨T,w⟩ := g.centered.toNormal.horizontal_data
  have ht := w.minimal.horizontal w.left
  have hu := w.minimal.horizontal_right w.right
  obtain ⟨n,R,hr⟩ := fraction ht.bound (by decide) hu.bound
  have hne := w.top_orders.1
  have ha := pow_ne_zero n hne
  obtain ⟨hn,ho⟩ := Fourteen345.pole g.toBranch (.inl rfl) (by decide +kernel)
    ht hr (mul_ne_zero ha hne)
  exact w.single_strict (fun t ht => (other_rows w g (.inr rfl) t ht).trans (by decide)) hr
    ha hn ho (by decide) (by decide)

end J2.ThreeSeventySeven
