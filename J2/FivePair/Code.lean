module

public import J2.FivePair.Invariant
public import J2.FivePair.Obstruction
public import J2.TwoEighty.Quintic

/-! # Reading the normalized angular coordinates -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial GD Check

variable {K : Type*} [Field K] {a b c d e u v w t J L : K}
    {A B f g l s : K[X]}

def code (a c d e v : K) (i : ℕ) : K :=
  if i = 2 then a else if i = 3 then c else if i = 5 then d else if i = 7 then e else v

def determinant (a c d e : K) := e*(32*a*e+4*c^2+8*d-1)

local macro "split_values " s:ident : tactic =>
  `(tactic| simp only [value_one,
    show value $s 4 = value $s 2*value $s 2 from value_mul $s 2 2,
    show value $s 6 = value $s 2*value $s 3 from value_mul $s 2 3,
    show value $s 8 = value $s 2*value $s 4 from value_mul $s 2 4,
    show value $s 9 = value $s 3*value $s 3 from value_mul $s 3 3,
    show value $s 10 = value $s 2*value $s 5 from value_mul $s 2 5,
    show value $s 12 = value $s 2*value $s 6 from value_mul $s 2 6,
    show value $s 14 = value $s 2*value $s 7 from value_mul $s 2 7,
    show value $s 15 = value $s 3*value $s 5 from value_mul $s 3 5,
    show value $s 16 = value $s 2*value $s 8 from value_mul $s 2 8,
    show value $s 18 = value $s 2*value $s 9 from value_mul $s 2 9,
    show value $s 20 = value $s 2*value $s 10 from value_mul $s 2 10,
    show value $s 21 = value $s 3*value $s 7 from value_mul $s 3 7,
    show value $s 25 = value $s 5*value $s 5 from value_mul $s 5 5,
    show value $s 27 = value $s 3*value $s 9 from value_mul $s 3 9,
    show value $s 28 = value $s 2*value $s 14 from value_mul $s 2 14,
    show value $s 30 = value $s 2*value $s 15 from value_mul $s 2 15,
    show value $s 32 = value $s 2*value $s 16 from value_mul $s 2 16,
    show value $s 35 = value $s 5*value $s 7 from value_mul $s 5 7,
    show value $s 36 = value $s 2*value $s 18 from value_mul $s 2 18,
    show value $s 40 = value $s 2*value $s 20 from value_mul $s 2 20,
    show value $s 42 = value $s 2*value $s 21 from value_mul $s 2 21,
    show value $s 45 = value $s 3*value $s 15 from value_mul $s 3 15,
    show value $s 49 = value $s 7*value $s 7 from value_mul $s 7 7,
    show value $s 50 = value $s 2*value $s 25 from value_mul $s 2 25,
    show value $s 54 = value $s 2*value $s 27 from value_mul $s 2 27,
    show value $s 56 = value $s 2*value $s 28 from value_mul $s 2 28,
    show value $s 60 = value $s 2*value $s 30 from value_mul $s 2 30,
    show value $s 63 = value $s 3*value $s 21 from value_mul $s 3 21,
    show value $s 70 = value $s 2*value $s 35 from value_mul $s 2 35,
    show value $s 72 = value $s 2*value $s 36 from value_mul $s 2 36,
    show value $s 80 = value $s 2*value $s 40 from value_mul $s 2 40,
    show value $s 84 = value $s 2*value $s 42 from value_mul $s 2 42,
    show value $s 98 = value $s 2*value $s 49 from value_mul $s 2 49,
    show value $s 100 = value $s 2*value $s 50 from value_mul $s 2 50,
    show value $s 144 = value $s 2*value $s 72 from value_mul $s 2 72,
    value_prime $s (by decide : Nat.Prime 2),
    value_prime $s (by decide : Nat.Prime 3),
    value_prime $s (by decide : Nat.Prime 5),
    value_prime $s (by decide : Nat.Prime 7),
    value_prime $s (by decide : Nat.Prime 11)])

theorem jac (a c d e : K) :
    Check.eval (code a c d e (determinant a c d e)) Exact.jacobian = 0 := by
  let σ := code a c d e (determinant a c d e)
  change Check.eval σ _ = 0
  simp only [Exact.jacobian,Check.eval]
  split_values σ
  norm_num [σ,code,determinant]
  ring

structure Equations (a c d e : K) : Prop where
  gap7 : a-3*c+8*e-8*a*d+8*c*d-4*a*c^2 = 0
  gap8 : 7+30*a^2-48*d-42*a*c-48*c^2+240*a*e-240*a^2*d+128*c*e+64*d^2+112*a*c*d
    -120*a^2*c^2 = 0
  gap9 : 2*a+c+4*e+4*a^3-16*a*d-8*c*d-8*a*c^2-4*c^3+32*a^2*e+32*d*e-32*a^3*d+32*a*c*e
    -16*a^3*c^2 = 0
  gap10 : a^2+d+a*c+5*a*e+a^4-8*a^2*d+10*c*e-8*d^2-8*a*c*d-4*a^2*c^2-4*c^2*d+40*e^2
    -4*a*c^3+8*a^3*e+8*a*d*e-8*a^4*d+8*a^2*c*e-4*a^4*c^2 = 0

theorem Equations.rows (h : Equations a c d e) (v : K) :
    Zeroes (code a c d e v) Exact.rows := by
  let σ := code a c d e v
  change Zeroes σ _
  rw [Exact.rows]
  refine ((((Check.empty σ).cons ?_).cons ?_).cons ?_).cons ?_
  all_goals
    simp only [Check.eval]
    split_values σ
    norm_num [σ,code]
    first | linear_combination h.gap10 | linear_combination h.gap9 |
      linear_combination h.gap8 | linear_combination h.gap7

def phaseOne (a c d e : K) : K :=
  (-12*a+27*c-54*e+96*a*d-42*a^2*c-108*c*d+96*a*c^2-18*c^3+216*d*e-168*a*c*e
    -192*a*d^2+168*a^2*c*d)/64

def phaseTwo (a c d e : K) : K :=
  (-3+6*a^2+24*d-48*a*c+39*c^2+48*a*e-48*a^2*d-96*c*e-48*d^2+192*a*c*d
    -48*a^2*c^2-60*c^2*d+120*e^2+36*a*c^3-192*a*d*e+96*a^2*d^2)/32

variable [CharZero K]

theorem phaseOne_rep (a c d e v : K) : Rep (code a c d e v)
    Exact.phaseOne (phaseOne a c d e) := by
  let σ := code a c d e v
  change Rep σ _ _
  refine ⟨by decide +kernel,?_⟩
  simp only [Exact.phaseOne,Check.eval]
  split_values σ
  norm_num [σ,code,phaseOne]
  ring

theorem phaseTwo_rep (a c d e v : K) : Rep (code a c d e v)
    Exact.phaseTwo (phaseTwo a c d e) := by
  let σ := code a c d e v
  change Rep σ _ _
  refine ⟨by decide +kernel,?_⟩
  simp only [Exact.phaseTwo,Check.eval]
  split_values σ
  norm_num [σ,code,phaseTwo]
  ring

theorem Equations.saturated (h : Equations a c d e) (he : e ≠ 0) (v : K) :
    Zeroes (code a c d e v) Exact.basis :=
  Exact.saturated (h.rows v) (by rw [value_prime _ (by decide : Nat.Prime 7)]; exact he)

theorem Equations.invariant (h : Equations a c d e) (he : e ≠ 0) :
    Horner.val (determinant a c d e ^ 2) Exact.angle = 0 ∧
    (Exact.mixedScale:K)*(c*determinant a c d e) +
      Horner.val (determinant a c d e ^ 2) Exact.mixed = 0 := by
  have hu := Exact.invariant (h.saturated he _) (jac a c d e)
  rw [value_prime _ (by decide : Nat.Prime 11),value_prime _ (by decide : Nat.Prime 3)] at hu
  exact hu

theorem Equations.obstruct (h : Equations a c d e) (he : e ≠ 0)
    (hb : 5*b^3+6*b^2+20*b+120 = 0)
    (hk : (4+5*b)*phaseTwo a c d e-8*(5+b)*c*phaseOne a c d e = 0) : False := by
  apply Exact.obstruct (h.saturated he 0) (phaseOne_rep ..) (phaseTwo_rep ..) hb
  rw [value_prime _ (by decide : Nat.Prime 3)]
  exact hk

end J2.FivePair
