module

public import J2.TwoTwenty.System
public import J2.Check.PackedRow

/-! # Packed certification of formulas with one univariate parameter -/

@[expose] public section
namespace J2.TwoTwenty.Verify
open Check.Packed

/-- The parameter has label 2. The projective coordinates use odd primes. -/
def Represents {E : Type*} [Field E] (σ : ℕ → E) := Means σ 2
def scalar (w : Word) : Expr := [(1,w)]
def variableAt (i : ℕ) : Expr := [(i,lit 1)]
def integer (x : ℤ) (b : Expr) : Expr := scale 1 (lit (x%31).toNat) b
def minus (a b : Expr) := merge a (integer (-1) b)
def square (a : Expr) := mul a a

def accumulate (f : ℕ → Expr) : ℕ → Expr
  | 0 => []
  | i+1 => merge (accumulate f i) (f i)

variable {E : Type*} [Field E] {σ : ℕ → E} {a b : Expr} {x y : E}

namespace Represents

theorem atom (σ : ℕ → E) (i : ℕ) : Represents σ (variableAt i) (Check.value σ i) := by
  simpa only [Represents,variableAt,mul_one] using Means.atom i (word_one (Check.value σ 2))

theorem constant {w : Word} (h : Encodes (Check.value σ 2) w x) : Represents σ (scalar w) x := by
  simpa only [Represents,scalar,Check.value_one,one_mul] using Means.atom 1 h

theorem add (h : Represents σ a x) (g : Represents σ b y) :
    Represents σ (merge a b) (x+y) := Means.merge h g

theorem times (h : Represents σ a x) (g : Represents σ b y) :
    Represents σ (mul a b) (x*y) := Means.mul h g

theorem sq (h : Represents σ a x) : Represents σ (square a) (x^2) := by
  rw [pow_two]
  exact h.times h

theorem sum {f : ℕ → Expr} {u : ℕ → E} {n : ℕ}
    (he : ∀ i < n, Represents σ (f i) (u i)) :
    Represents σ (accumulate f n) (∑ i ∈ Finset.range n, u i) := by
  induction n with
  | zero => rw [Finset.range_zero,Finset.sum_empty]; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ,accumulate]
    exact (ih fun i hi => he i (by omega)).add (he _ (by omega))

variable [CharP E 31]

theorem int (z : ℤ) (h : Represents σ a x) :
    Represents σ (integer z a) ((z:E)*x) := by
  have hr := Means.scale h 1 (Check.Packed.constant (Check.value σ 2) ((z%(31:ℕ)).toNat))
  rw [char_cast (p := 31) (by decide),Check.value_one,one_mul] at hr
  exact hr

theorem sub (h : Represents σ a x) (g : Represents σ b y) :
    Represents σ (minus a b) (x-y) := by
  simpa [minus,sub_eq_add_neg] using h.add (g.int (-1))

theorem vanishes (h : Represents σ a x) (he : vanish 31 a = true) : x = 0 :=
  Means.zero h he

end Represents

end J2.TwoTwenty.Verify
