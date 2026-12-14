module

public import J2.GD.Double35.Terminal
public import J2.Poles.SwapPower

/-! # The swapped third power on the 36/9 column -/

@[expose] public section
noncomputable section
namespace J2.GD.Double35
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R S : Plane K}
    {f g : Polynomial K} {J z v : K}

abbrev Input (P Q R : Plane K) (f : Polynomial K) (J : K) := Data 3 5 9 7 9 11 P Q R f J

theorem local_value (h : Input P Q R f J) (hz : f.rootMultiplicity z = 2)
    (hf : f = (X-C z)^2*g)
    (hv : Value (center z Q) (center z (P^3)) 10 240 39 v) :
    Law J (g.eval z) v :=
  GD.Double35.terminal h.toFace hz hf hv (by decide) (by decide +kernel)
    (a := 13) (by decide) rfl rfl rfl (by decide)

omit [IsAlgClosed K] [CharZero K] in
theorem exchange (h : Input P Q R f J) : ∃ S, Table Q (P^3) S 45 81 11 :=
  h.swap_table (by decide) (by decide) 3

theorem vanish (h : Input P Q R f J) (hs : Table Q (P^3) S 45 81 11) :
    entry S 39 44 = 0 :=
  h.swap_vanish hs (G := 270) (H := 450) (j := 368) (by decide)
    rfl rfl (by decide) rfl (by decide)

theorem silent (h : Input P Q R f J) (z : K) : Silent Q (P^3) 5 1 240 39 z :=
  h.swap_silent (by decide) (by decide) (by decide) (by decide) z

end J2.GD.Double35
