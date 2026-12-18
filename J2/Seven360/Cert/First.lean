module

public import J2.Seven360.Cert.Columns

/-! # The first divisibility gives three rows -/

@[expose] public section
namespace J2.Seven360.Cert
open J2.Seven348.Triple hiding Equations correction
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

def firstL := multiple 2 (times (derive main) indeterminate)

theorem first_L : reduction firstL t1L [r14.l,r15.l,r16.l] = true := by decide +kernel
theorem first_A : reduction firstA t1A [r14.a,r15.a,r16.a] = true := by decide +kernel
theorem first_D : reduction firstD t1D [r14.d,r15.d,r16.d] = true := by decide +kernel
theorem first_B : reduction firstB t1B [r14.b,r15.b,r16.b] = true := by decide +kernel
theorem first_C : reduction firstC t1C [r14.c,r15.c,r16.c] = true := by decide +kernel

variable {K : Type*} [Field K] [CharP K 17] {x t z y a d b c l : K}

theorem first_values (h : Equations x t z y a d b c l) :
    Sat x t z y a d b c l r14 ∧ Sat x t z y a d b c l r15 ∧ Sat x t z y a d b c l r16 := by
  have e := (main_ok x t z y).deriv
  have v := (other_ok x t z y).power 4
  have he := ((((e.mult v).number 10).sub ((e.mult (quotient_ok x t z y)).number 2)).sub
    (((indeterminate_ok x t z y).mult v).number 10)).add ((auxiliary_ok x t z y).number 5)
  apply column_values
    (reduce ((e.mult (top_ok x t z y)).number 2) (by decide) first_A).2
    (reduce (e.number 2) (by decide) first_D).2
    (reduce ((e.mult v).number 16) (by decide) first_B).2
    (reduce he (by decide) first_C).2
    (reduce ((e.mult (indeterminate_ok x t z y)).number 2) (by decide) first_L).2
  have hf := h.first
  dsimp only [firstExpr,correction] at hf
  convert hf using 1
  push_cast
  ring

end J2.Seven360.Cert
