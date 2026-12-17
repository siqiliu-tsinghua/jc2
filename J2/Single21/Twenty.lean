module

public import J2.Single21.Midpoint
public import J2.Discriminant.Fourteen.End

/-! # Exclusion of all three charts with a separated twentyfold root -/

@[expose] public section
noncomputable section
namespace J2.Single21
open Polynomial

variable {K : Type*} [Field K] {a b c d e f g : Polynomial K} {u v z w J : K} {n : ℕ}
variable [CharZero K]

theorem twenty (h : System 7 a b c d e f g u v z w J) : False := by
  obtain ⟨_,_,_,_,_,_,hh⟩ := h.model
  obtain ⟨_,hs⟩ := hh.system (by decide) (by decide)
  exact Discriminant.Fourteen.exclude hs

theorem integral_width {P Q : Plane K} {a b t : K} (h : Input 0 P Q a b t J) : False := by
  obtain ⟨_,_,_,_,_,ht⟩ := h.reduce
  exact twenty ht.system

end J2.Single21
