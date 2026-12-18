module

public import J2.Seven360.Cert.Drop

/-! # The two source polynomials, their linear term and constants -/

@[expose] public section
namespace J2.Seven360.Cert
open J2.Seven348.Triple hiding Equations correction
open Polynomial Check.Packed

open Series Cell

def indeterminate : Series := [lit 0,lit 1]
def one : Series := [lit 1]

def main : Series := [mono 288 1,mono 24 1,mono 1 1,lit 1]
def other : Series := [mono 2304 1,lit 0,lit 1]
def line : Series := [mono 1 1,lit 3]

variable {K : Type*} [Field K] (x t z y : K)

theorem indeterminate_ok : Holds x t z y indeterminate X := by
  simpa [indeterminate] using Holds.cons (zero_ok x t z y) (.cons (lit_ok x t z y 1) .nil)

theorem one_ok : Holds x t z y one 1 := by
  simpa [one] using Holds.cons (lit_ok x t z y 1) .nil

theorem main_ok : Holds x t z y main (cubic x t z) := by
  have h := Holds.cons (mono_ok x t z y 288 1)
    (.cons (mono_ok x t z y 24 1) (.cons (mono_ok x t z y 1 1) (.cons (lit_ok x t z y 1) .nil)))
  norm_num [atIndex] at h
  convert h using 1 <;> first | rfl | unfold cubic; ring

theorem other_ok : Holds x t z y other (square y) := by
  have h := Holds.cons (mono_ok x t z y 2304 1)
    (.cons (zero_ok x t z y) (.cons (lit_ok x t z y 1) .nil))
  norm_num [atIndex] at h
  convert h using 1 <;> first | rfl | unfold square; ring

theorem line_ok : Holds x t z y line (slope x) := by
  have h := Holds.cons (mono_ok x t z y 1 1) (.cons (lit_ok x t z y 3) .nil)
  norm_num [atIndex] at h
  rw [map_ofNat] at h
  convert h using 1 <;> first | rfl | unfold slope; ring

end J2.Seven360.Cert
