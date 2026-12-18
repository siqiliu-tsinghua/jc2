module

public import J2.Orbit360.FiveEightLaw
public import J2.GD.Double35.End

/-! # The swapped cubic test at the double points -/

@[expose] public section
noncomputable section
namespace J2.Orbit360
open Polynomial Poles Residue

namespace FiveEight
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}
    {f g : Polynomial K} {J z v : K} {D c B a N i : ℕ}

abbrev Setup (P Q R : Plane K) (f : K[X]) (J : K) := Data 5 8 9 7 9 11 P Q R f J

variable {R S : Plane K}

theorem local_value (h : Setup P Q R f J) (hz : f.rootMultiplicity z = 2)
    (hf : f = (X-C z)^2*g)
    (hv : Value (center z Q) (center z (P^3)) 16 240 66 v) :
    Law J (g.eval z) v := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced
    (by decide +kernel) (a := 22) (b := 5) (by decide) (by decide)
  have he' := t.endForm h' path h.first h.second (h.centered z) hf
    (by decide : 5*9=22*2+1) (by decide) (by decide)
  have ht : Value (center z Q) (x K^0*(center z P)^3) 16 240 66 v := by
    simpa only [pow_zero,one_mul,map_pow] using hv
  have hw := ht.swapped_power (by decide) path
  rw [pow_zero,one_mul] at hw
  obtain ⟨T,hT,hr,hdiv⟩ := hw.leading (by decide) t.ap t.bp t.second
    (t.first.inward_power 3) (by decide) (by decide) he'.db
  rw [t.first.initial_power] at hdiv
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at he'
  exact law he' h.jn hT hr hdiv

omit [IsAlgClosed K] [CharZero K] in
theorem exchange (h : Setup P Q R f J) : ∃ S, Table Q (P^3) S 72 135 11 :=
  h.swap_table (by decide) (by decide) 3

theorem vanish (h : Setup P Q R f J) (hs : Table Q (P^3) S 72 135 11) :
    entry S 66 71 = 0 :=
  h.swap_vanish hs (G := 450) (H := 720) (j := 638) (by decide)
    rfl rfl (by decide) rfl (by decide)

theorem silent (h : Setup P Q R f J) (z : K) : Silent Q (P^3) 8 1 240 66 z :=
  h.swap_silent (by decide) (by decide) (by decide) (by decide) z

end FiveEight

end J2.Orbit360
