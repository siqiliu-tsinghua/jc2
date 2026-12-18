module

public import J2.Seven360.Cert.Cell

/-! # Checking one row of the characteristic-seventeen certificate -/

@[expose] public section
namespace J2.Seven360.Cert
open Polynomial Check.Packed

namespace Cell

variable {K : Type*} [Field K] {x t z y a b : K} {v : Cell} {n : ℕ}

noncomputable def denote (x t z y : K) (n : ℕ) := Classical.choose (read_ok x t z y n)

theorem denote_ok (x t z y : K) (n : ℕ) : Encodes x t z y (read n) (denote x t z y n) :=
  Classical.choose_spec (read_ok x t z y n)

def matchesLit (v : Cell) (n : ℕ) := test (plus v (prod (lit 16) (read n)))

variable [CharP K 17]

theorem Encodes.eq (h : Encodes x t z y v a) (he : matchesLit v n = true) :
    a = denote x t z y n := by
  have h₁ := (h.add ((lit_ok x t z y 16).mul (denote_ok x t z y n))).zero he
  have h₂ := CharP.cast_eq_zero K 17
  push_cast at h₁ h₂
  linear_combination h₁-denote x t z y n*h₂

@[simp] theorem denote_zero (x t z y : K) : denote x t z y 0 = 0 :=
  ((zero_ok x t z y).eq (by decide +kernel : matchesLit (lit 0) 0 = true)).symm

@[simp] theorem denote_one (x t z y : K) : denote x t z y 32 = 1 := by
  simpa using ((lit_ok x t z y 1).eq (by decide +kernel : matchesLit (lit 1) 32 = true)).symm

end Cell

open Cell

structure Row where
  a : ℕ
  d : ℕ
  b : ℕ
  c : ℕ
  l : ℕ

variable {K : Type*} [Field K] {x t z y a d b c l : K} {db : List Row} {r : Row} {ws : List ℕ}

def Sat (x t z y a d b c l : K) (r : Row) : Prop :=
  denote x t z y r.a*a + denote x t z y r.d*d + denote x t z y r.b*b + denote x t z y r.c*c +
    denote x t z y r.l*l = 0

def Known (x t z y a d b c l : K) (db : List Row) : Prop :=
  ∀ r ∈ db, Sat x t z y a d b c l r

def mix (col : Row → ℕ) : List Row → List ℕ → Cell
  | [], _ => lit 0
  | _::_, [] => lit 0
  | h::l, w::p =>
    if w == 0 then mix col l p
    else plus (prod (read w) (read (col h))) (mix col l p)

noncomputable def combo (x t z y : K) (col : Row → ℕ) : List Row → List ℕ → K
  | [], _ => 0
  | _::_, [] => 0
  | h::l, w::p =>
    if w == 0 then combo x t z y col l p
    else denote x t z y w*denote x t z y (col h)+combo x t z y col l p

theorem mix_ok (x t z y : K) (col : Row → ℕ) (db : List Row) (ws : List ℕ) :
    Encodes x t z y (mix col db ws) (combo x t z y col db ws) := by
  induction db generalizing ws with
  | nil => exact zero_ok x t z y
  | cons r l ih =>
    cases ws with
    | nil => exact zero_ok x t z y
    | cons w p =>
      rw [mix,combo]
      split
      · exact ih _
      exact ((denote_ok _ _ _ _ w).mul (denote_ok _ _ _ _ (col r))).add (ih p)

theorem Known.combine (h : Known x t z y a d b c l db) (ws : List ℕ) :
    combo x t z y Row.a db ws*a+combo x t z y Row.d db ws*d+
    combo x t z y Row.b db ws*b+combo x t z y Row.c db ws*c+
    combo x t z y Row.l db ws*l = 0 := by
  induction db generalizing ws with
  | nil => simp [combo]
  | cons r l ih =>
    cases ws with
    | nil => simp [combo]
    | cons w p =>
      have h₁ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) p
      simp only [combo]
      split
      · exact h₁
      have h₂ := h r (by simp)
      unfold Sat at h₂
      linear_combination denote x t z y w*h₂+h₁

def check (db : List Row) (r : Row) (ws : List ℕ) :=
  matchesLit (mix Row.a db ws) r.a && matchesLit (mix Row.d db ws) r.d &&
  matchesLit (mix Row.b db ws) r.b && matchesLit (mix Row.c db ws) r.c &&
  matchesLit (mix Row.l db ws) r.l

theorem Known.step [CharP K 17] (h : Known x t z y a d b c l db)
    (he : check db r ws = true) : Known x t z y a d b c l (r::db) := by
  simp only [check,Bool.and_eq_true] at he
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · rw [Sat,← (mix_ok x t z y Row.a db ws).eq he.1.1.1.1,
      ← (mix_ok x t z y Row.d db ws).eq he.1.1.1.2,← (mix_ok x t z y Row.b db ws).eq he.1.1.2,
      ← (mix_ok x t z y Row.c db ws).eq he.1.2,← (mix_ok x t z y Row.l db ws).eq he.2]
    exact h.combine ws
  exact h i hi

end J2.Seven360.Cert
