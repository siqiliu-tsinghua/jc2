module

public import J2.Seven360.Cert.Witness

/-! # Top thirteen coefficients in the reduced potential -/

@[expose] public section
namespace J2.Seven360.Cert
open J2.Seven348.Triple hiding Equations correction
open Polynomial Check.Packed

open Series Cell

def upper := (times (raise main 12) (raise (plus main other) 9)).drop 51

theorem top_check : testEq upper (readAll tTop) = true := by decide +kernel

variable {K : Type*} [Field K] [CharP K 17] (x t z y : K)

theorem top_eq :
    headPart (cubic x t z) (cubic x t z+square y) = value x t z y tTop := by
  have h := main_ok x t z y
  exact (((h.power 12).mult ((h.add (other_ok x t z y)).power 9)).drop 51).eq
    (value_ok x t z y tTop) top_check

theorem top_ok : Holds x t z y (readAll tTop)
    (headPart (cubic x t z) (cubic x t z+square y)) := by
  rw [top_eq]
  exact value_ok x t z y tTop

end J2.Seven360.Cert
