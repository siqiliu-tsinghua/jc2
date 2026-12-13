module

public import J2.Poles.Double

/-! # Evaluating a single double pole after all integer translations -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R : Plane K}
  {J v z : K} {f g : Polynomial K}

namespace OneTwentyFive
open Polynomial Poles Residue

abbrev Input (P Q R : Plane K) (f : Polynomial K) (J : K) := Data 3 5 5 4 5 6 P Q R f J

theorem single (h : Input P Q R f J) (hz : f.rootMultiplicity z = 2)
    (hf : f = (X-C z)^2*g) (hu : g.eval z ≠ 0)
    (hv : Value (center z P) (center z Q) 6 50 12 v) :
    15*v^3*(g.eval z)^2 = -8*J := by
  exact double_value (h.chart hz (by decide)) h.first h.second (h.centered z)
    (by decide) rfl rfl (by decide +kernel) (by decide) hf hu hv

end OneTwentyFive
end J2
