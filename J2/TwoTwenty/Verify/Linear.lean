module

public import J2.TwoTwenty.Verify.Arithmetic

/-! # Representing the ten linear constraints including the resonant convolution -/

@[expose] public section
namespace J2.TwoTwenty.Verify
open Check.Packed

structure Encoding {E : Type*} [Field E] (σ : ℕ → E) (p : Coords E)
    (k h : ℕ → E) (u w : ℕ → Expr) : Prop where
  m : Represents σ (variableAt 3) p.m
  a : Represents σ (variableAt 5) p.u
  y : Represents σ (variableAt 7) p.y
  c : Represents σ (variableAt 11) p.c
  alpha : Represents σ (variableAt 13) p.A
  omega : Represents σ (variableAt 17) p.w
  head : ∀ j, Represents σ (u j) (k j)
  tail : ∀ j, 23 ≤ j → j < 31 → Represents σ (w j) (p.l*h j)

def startCode (i : ℕ) :=
  merge (integer (headTerm 5 i) (variableAt 3)) (integer (21-5*i) (variableAt 13))

def middleCode (i : ℕ) :=
  merge (integer (midTerm 5 20 i) (variableAt 5)) (integer (22-5*i) (variableAt 17))

def finishCode (i : ℕ) :=
  merge (integer (endTerm 20 i) (variableAt 7)) (integer (gapTerm i) (variableAt 11))

def tailCode (u w : ℕ → Expr) (i : ℕ) :=
  accumulate (fun j => integer (5*((i:ℤ)-j)-(23+j)) (mul (u (i-j)) (w (23+j)))) (i+1)

def rowCode (u w : ℕ → Expr) (i : ℕ) :=
  merge (merge (merge (mul (startCode (i+2)) (u (i+2))) (mul (middleCode (i+1)) (u (i+1))))
    (mul (finishCode i) (u i))) (tailCode u w i)

variable {E : Type*} [Field E] [CharP E 31] {σ : ℕ → E} {p : Coords E}
  {k h : ℕ → E} {u w : ℕ → Expr}

namespace Encoding

theorem start_ok (e : Encoding σ p k h u w) (i : ℕ) :
    Represents σ (startCode i) (start 5 p i) := by
  have he := (e.m.int (headTerm 5 (i:ℤ))).add (e.alpha.int (21-5*(i:ℤ)))
  unfold headTerm at he
  push_cast at he
  rw [start,mul_comm p.m,headTerm,show (25:E)*5=125 by norm_num]
  exact he

theorem middle_ok (e : Encoding σ p k h u w) (i : ℕ) :
    Represents σ (middleCode i) (middle 5 20 p i) := by
  have he := (e.a.int (midTerm 5 20 (i:ℤ))).add (e.omega.int (22-5*(i:ℤ)))
  unfold midTerm at he
  push_cast at he
  rw [middle,mul_comm p.u]
  exact he

theorem finish_ok (e : Encoding σ p k h u w) (i : ℕ) :
    Represents σ (finishCode i) (finish 20 p i) := by
  have he := (e.y.int (endTerm 20 (i:ℤ))).add (e.c.int (gapTerm (i:ℤ)))
  unfold endTerm gapTerm at he
  push_cast at he
  rw [finish,mul_comm p.y,mul_comm p.c]
  exact he

theorem tail_ok (e : Encoding σ p k h u w) (i : ℕ) (hi : i < 8) :
    Represents σ (tailCode u w i) (p.l*resonance k h i) := by
  rw [resonance,Finset.mul_sum]
  refine Represents.sum fun j hj => ?_
  have he := ((e.head (i-j)).times (e.tail (23+j) (by omega) (by omega))).int
    (5*((i:ℤ)-j)-(23+j))
  push_cast at he
  rw [mul_left_comm p.l, mul_assoc]
  exact he

theorem row_ok (e : Encoding σ p k h u w) (i : ℕ) (hi : i < 8) :
    Represents σ (rowCode u w i) (row 5 20 k h p i) := by
  have he := ((((e.start_ok (i+2)).times (e.head (i+2))).add
    ((e.middle_ok (i+1)).times (e.head (i+1)))).add
    ((e.finish_ok i).times (e.head i))).add (e.tail_ok i hi)
  push_cast at he
  exact he

end Encoding

end J2.TwoTwenty.Verify
