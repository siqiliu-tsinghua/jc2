module

public import J2.Seven360.Cert.Step
public import J2.Seven360.Equations

/-! # Packed coefficients in the univariate divisibility identities -/

@[expose] public section
namespace J2.Seven360.Cert
open J2.Seven348.Triple hiding Equations correction
open Polynomial Check.Packed

open Cell

/-- A short polynomial in Y with packed four-variable coefficients. -/
abbrev Series := List Cell

namespace Series

def plus : Series → Series → Series
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => x.plus y :: plus xs ys

def scale (a : Cell) (ys : Series) := ys.map (prod a)

def times : Series → Series → Series
  | [], _ => []
  | x::xs, ys => plus (scale x ys) (lit 0 :: times xs ys)

def raise (xs : Series) : ℕ → Series
  | 0 => [lit 1]
  | n+1 => times xs (raise xs n)

def minus (xs ys : Series) := plus xs (scale (lit 16) ys)

def byIndex : Series → ℕ → Series
  | [], _ => []
  | x::xs, n => prod (lit n) x :: byIndex xs (n+1)

def derive (xs : Series) := byIndex xs.tail 1

def readAll (xs : List ℕ) := xs.map Cell.read

def testEq (xs ys : Series) := (minus xs ys).all test

variable {K : Type*} [Field K] {x t z y u : K} {f g : K[X]} {xs ys : Series} {a : Cell}

inductive Holds (x t z y : K) : Series → K[X] → Prop where
  | nil : Holds x t z y [] 0
  | cons {c : Cell} {u : K} {xs : Series} {f : K[X]} :
      Encodes x t z y c u → Holds x t z y xs f → Holds x t z y (c::xs) (C u+X*f)

noncomputable def value (x t z y : K) : List ℕ → K[X]
  | [] => 0
  | i::s => C (denote x t z y i)+X*value x t z y s

theorem value_ok (x t z y : K) (s : List ℕ) :
    Holds x t z y (readAll s) (value x t z y s) := by
  induction s with
  | nil => exact .nil
  | cons i s ih => exact .cons (denote_ok x t z y i) ih

theorem Holds.add (h : Holds x t z y xs f) (k : Holds x t z y ys g) :
    Holds x t z y (plus xs ys) (f+g) := by
  induction h generalizing g ys with
  | nil => simpa [plus] using k
  | cons hx _ ih =>
    cases k with
    | nil =>
      simp only [plus,add_zero]
      exact .cons hx (by assumption)
    | cons hy hy' =>
      rw [plus,add_add_add_comm,← map_add,← mul_add]
      exact .cons (hx.add hy) (ih hy')

theorem Holds.smul (h : Holds x t z y xs f) (k : Encodes x t z y a u) :
    Holds x t z y (scale a xs) (C u*f) := by
  induction h with
  | nil =>
    rw [mul_zero]
    exact .nil
  | cons hx _ ih =>
    rw [mul_add,← map_mul,mul_left_comm (C u) X]
    exact .cons (k.mul hx) ih

theorem Holds.mult (h : Holds x t z y xs f) (k : Holds x t z y ys g) :
    Holds x t z y (times xs ys) (f*g) := by
  induction h with
  | nil =>
    rw [zero_mul]
    exact .nil
  | cons hx _ ih =>
    rw [times,add_mul,mul_assoc X]
    exact (k.smul hx).add (by simpa using Holds.cons (zero_ok x t z y) ih)

theorem Holds.power (h : Holds x t z y xs f) (n : ℕ) :
    Holds x t z y (raise xs n) (f^n) := by
  induction n with
  | zero =>
    simpa [raise] using Holds.cons (lit_ok x t z y 1) .nil
  | succ n ih =>
    rw [pow_succ']
    exact h.mult ih

theorem Holds.number (h : Holds x t z y xs f) (n : ℕ) :
    Holds x t z y (scale (lit n) xs) ((n : K[X])*f) := by
  simpa only [map_natCast] using h.smul (lit_ok x t z y n)

theorem Holds.by_index (h : Holds x t z y xs f) (n : ℕ) :
    Holds x t z y (byIndex xs n) ((n : K[X])*f+X*derivative f) := by
  induction h generalizing n with
  | nil =>
    simp only [mul_zero,map_zero,add_zero]
    exact .nil
  | @cons a u xs f hx _ ih =>
    have hh := Holds.cons ((lit_ok x t z y n).mul hx) (ih (n+1))
    rw [map_mul,map_natCast,Nat.cast_add,Nat.cast_one] at hh
    rw [map_add,derivative_C,derivative_mul,derivative_X]
    convert hh using 1 <;> first | rfl | ring

theorem Holds.deriv (h : Holds x t z y xs f) :
    Holds x t z y (derive xs) (derivative f) := by
  cases h with
  | nil =>
    rw [map_zero]
    exact .nil
  | cons _ hs =>
    simpa only [derive,List.tail_cons,map_add,derivative_C,derivative_mul,derivative_X,
      zero_add,Nat.cast_one]
      using hs.by_index 1

variable [CharP K 17]

theorem Holds.sub (h : Holds x t z y xs f) (k : Holds x t z y ys g) :
    Holds x t z y (minus xs ys) (f-g) := by
  have he : f-g = f+((16 : ℕ) : K[X])*g := by
    have h₀ := congrArg (C : K →+* K[X]) (CharP.cast_eq_zero K 17)
    simp only [map_natCast,map_zero] at h₀
    push_cast at h₀ ⊢
    linear_combination -g*h₀
  rw [he]
  exact h.add (k.number 16)

theorem Holds.zero (h : Holds x t z y xs f) (e : xs.all test = true) : f = 0 := by
  induction h with
  | nil => rfl
  | cons hx _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at e
    simp [hx.zero e.1,ih e.2]

theorem Holds.eq (h : Holds x t z y xs f) (k : Holds x t z y ys g)
    (e : testEq xs ys = true) : f = g :=
  sub_eq_zero.mp ((h.sub k).zero e)

end Series

end J2.Seven360.Cert
