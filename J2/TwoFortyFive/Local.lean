module

public import J2.GD.Double35.Terminal
public import J2.Poles.SwapPower

/-! # The swapped cubic residue at slope 10/3 and its two global bounds -/

@[expose] public section
noncomputable section
namespace J2.TwoFortyFive
open Polynomial Poles Residue GD.Double35

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R S : Plane K}
    {f g : Polynomial K} {J z v : K}

abbrev Input (P Q R : Plane K) (f : Polynomial K) (J : K) := Data 3 5 7 6 7 8 P Q R f J

theorem local_value (h : Input P Q R f J) (hz : f.rootMultiplicity z = 2)
    (hf : f = (X-C z)^2*g)
    (hv : Value (center z Q) (center z (P^3)) 10 240 30 v) :
    Law J (g.eval z) v :=
  GD.Double35.terminal h.toFace hz hf hv (by decide) (by decide +kernel)
    (a := 10) (by decide) rfl rfl rfl (by decide)

omit [IsAlgClosed K] [CharZero K] in
theorem exchange (h : Input P Q R f J) : ∃ S, Table Q (P^3) S 35 63 8 :=
  h.swap_table (by decide) (by decide) 3

theorem vanish (h : Input P Q R f J) (hs : Table Q (P^3) S 35 63 8) :
    entry S 30 34 = 0 :=
  h.swap_vanish hs (G := 147) (H := 245) (j := 202) (by decide)
    rfl rfl (by decide) rfl (by decide)

theorem silent (h : Input P Q R f J) (z : K) : Silent Q (P^3) 5 1 240 30 z :=
  h.swap_silent (by decide) (by decide) (by decide) (by decide) z

end J2.TwoFortyFive
