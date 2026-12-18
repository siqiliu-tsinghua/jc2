module

public import J2.Seven348.Triple.Cert.Columns

/-! # The first divisibility gives three rows -/

@[expose] public section
namespace J2.Seven348.Triple.Cert
open Polynomial Check.Packed

open Series Cell

def multiple (n : ℕ) := Series.scale (lit n)

def firstA := multiple 2 (times (derive main) (readAll tTop))
def firstD := multiple 2 (derive main)
def firstB := multiple 16 (times (derive main) (raise other 4))
def firstC :=
  plus (minus (minus (multiple 10 (times (derive main) (raise other 4)))
    (multiple 2 (times (derive main) (readAll tQuot))))
    (multiple 10 (times indeterminate (raise other 4)))) (multiple 5 (readAll tAux))

theorem first_A : reduction firstA t1A [r9.a,r10.a,r11.a] = true := by decide +kernel
theorem first_D : reduction firstD t1D [r9.d,r10.d,r11.d] = true := by decide +kernel
theorem first_B : reduction firstB t1B [r9.b,r10.b,r11.b] = true := by decide +kernel
theorem first_C : reduction firstC t1C [r9.c,r10.c,r11.c] = true := by decide +kernel

variable {K : Type*} [Field K] [CharP K 17] {x t z y a d b c : K}

theorem first_values (h : Equations x t z y a d b c) :
    Sat x t z y a d b c r9 ∧ Sat x t z y a d b c r10 ∧ Sat x t z y a d b c r11 := by
  have e := (main_ok x t z y).deriv
  have v := (other_ok x t z y).power 4
  have he := ((((e.mult v).number 10).sub ((e.mult (quotient_ok x t z y)).number 2)).sub
    (((indeterminate_ok x t z y).mult v).number 10)).add ((auxiliary_ok x t z y).number 5)
  apply column_values
    (reduce ((e.mult (top_ok x t z y)).number 2) (by decide) first_A).2
    (reduce (e.number 2) (by decide) first_D).2
    (reduce ((e.mult v).number 16) (by decide) first_B).2
    (reduce he (by decide) first_C).2
  have hf := h.first
  dsimp only [firstExpr,correction] at hf
  convert hf using 1
  push_cast
  ring

end J2.Seven348.Triple.Cert
