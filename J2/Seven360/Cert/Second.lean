module

public import J2.Seven360.Cert.First

/-! # The second divisibility gives the last three rows -/

@[expose] public section
namespace J2.Seven360.Cert
open J2.Seven348.Triple hiding Equations correction
open Polynomial Check.Packed

open Series Cell

def secondA := multiple 2 (times (raise (derive main) 2) (derive (readAll tTop)))
def secondB := minus [] (multiple 32 (times (times line (derive main)) (raise other 4)))

def secondC :=
  let e := derive main
  let v := raise other 4
  let l := plus e (multiple 2 indeterminate)
  let p := minus (times line (readAll tAux)) (multiple 30 (times (times line indeterminate) v))
  let q := plus (plus p (multiple 2 (times (times line l) v))) (multiple 16 (raise other 5))
  let u := minus q (multiple 6 (times (times e (raise l 2)) (raise other 3)))
  let w := plus (plus u (multiple 6 (times (times (plus line one) e) v))) (multiple 10 (times e v))
  let j := plus w (multiple 80 (times (times e (raise indeterminate 2)) (raise other 3)))
  minus j (multiple 2 (times (raise e 2) (derive (readAll tQuot))))

def secondL := multiple 2 (raise (derive main) 2)

theorem second_L : reduction secondL t2L [r17.l,r18.l,r19.l] = true := by decide +kernel
theorem second_A : reduction secondA t2A [r17.a,r18.a,r19.a] = true := by decide +kernel
theorem second_D : reduction [] t2D [r17.d,r18.d,r19.d] = true := by decide +kernel
theorem second_B : reduction secondB t2B [r17.b,r18.b,r19.b] = true := by decide +kernel
theorem second_C : reduction secondC t2C [r17.c,r18.c,r19.c] = true := by decide +kernel

variable {K : Type*} [Field K] [CharP K 17] {x t z y a d b c l : K}

theorem second_values (h : Equations x t z y a d b c l) :
    Sat x t z y a d b c l r17 ∧ Sat x t z y a d b c l r18 ∧ Sat x t z y a d b c l r19 := by
  have e := (main_ok x t z y).deriv
  have m := other_ok x t z y
  have v := m.power 4
  have g := line_ok x t z y
  have i := indeterminate_ok x t z y
  have l := e.add (i.number 2)
  have p := (g.mult (auxiliary_ok x t z y)).sub (((g.mult i).mult v).number 30)
  have q := (p.add (((g.mult l).mult v).number 2)).add ((m.power 5).number 16)
  have u := q.sub (((e.mult (l.power 2)).mult (m.power 3)).number 6)
  have w := (u.add ((((g.add (one_ok x t z y)).mult e).mult v).number 6)).add
    ((e.mult v).number 10)
  have j := w.add (((e.mult (i.power 2)).mult (m.power 3)).number 80)
  have he := j.sub (((e.power 2).mult (quotient_ok x t z y).deriv).number 2)
  have h₀ : Holds x t z y [] 0 := .nil
  apply column_values
    (reduce (((e.power 2).mult (top_ok x t z y).deriv).number 2) (by decide) second_A).2
    (reduce h₀ (by decide) second_D).2
    (reduce (h₀.sub (((g.mult e).mult v).number 32)) (by decide) second_B).2
    (reduce he (by decide) second_C).2
    (reduce ((e.power 2).number 2) (by decide) second_L).2
  have hf := h.second
  dsimp only [secondExpr,correction] at hf
  rw [map_sub,map_add,map_add,derivative_C,derivative_C_mul,derivative_C_mul,
    derivative_C_mul,derivative_X] at hf
  convert hf using 1
  push_cast
  ring

end J2.Seven360.Cert
