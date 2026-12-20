module

public import J2.Check.Wide.Reduce
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Verifying univariate differential identities with sparse coefficients -/

@[expose] public section
namespace J2.Check.Wide

open Polynomial

abbrev Poly := List Expr
abbrev Table := List Codes

def num (n : ℕ) : Expr := [(1,lit n)]
def symbol (m : ℕ) : Expr := [(m,lit 1)]
def arg : Expr := [(1,indet)]

variable {K : Type*} [Field K] {σ : ℕ → K} {x u v : K} {a b : Expr} {s t : Poly}
  {P Q : K[X]} {p : ℕ}

theorem Means.num (σ : ℕ → K) (x : K) (n : ℕ) : Means σ x (Wide.num n) n :=
  atom (constant x n)

theorem Means.symbol (σ : ℕ → K) (x : K) {m : ℕ} (hm : Nat.Prime m) :
    Means σ x (Wide.symbol m) (σ m) := by
  simpa [value_prime σ hm,Wide.symbol] using single (σ:=σ) (constant x 1) m

theorem Means.arg (σ : ℕ → K) (x : K) : Means σ x Wide.arg x :=
  atom (variable_word x)

theorem Means.smul (h : Means σ x a u) (i : ℕ) :
    Means σ x (scale 1 (lit i) a) (i*u) := by
  simpa [value_one] using h.times (constant x i) 1

theorem Means.neg [CharP K p] (h : Means σ x a u) (hp : 0 < p) :
    Means σ x (scale 1 (lit (p-1)) a) (-u) := by
  simpa [Nat.cast_sub hp,CharP.cast_eq_zero K p] using h.smul (p-1)

theorem Means.eq [CharP K p] {l : Rules} (ha : Means σ x a u) (hb : Means σ x b v)
    (hl : Valid σ x l) (hp : 0 < p) (hq : p ≤ 2048)
    (he : check p l (merge a (scale 1 (lit (p-1)) b)) = true) : u = v := by
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact (ha.add (hb.neg hp)).check_ok hl hq he

def fromTable (l : Table) : Poly := l.map load

def padd : Poly → Poly → Poly
  | [], q => q
  | a::s, [] => a::s
  | a::s, b::t => merge a b :: padd s t

def pmul : Poly → Poly → Poly
  | [], _ => []
  | a::s, t => padd (t.map (mul a)) ([]::pmul s t)

def peval (b : Expr) : Poly → Expr
  | [] => []
  | a::s => merge a (mul b (peval b s))

def weight : ℕ → Poly → Poly
  | _, [] => []
  | i, a::s => scale 1 (lit i) a :: weight (i+1) s

def diff (s : Poly) := weight 1 s.tail

def atCoeff (s : Poly) (i : ℕ) : Expr := s[i]?.getD []

inductive Models (σ : ℕ → K) (x : K) : Poly → K[X] → Prop
  | nil : Models σ x [] 0
  | cons {a : Expr} {s : Poly} {u : K} {P : K[X]} :
      Means σ x a u → Models σ x s P → Models σ x (a::s) (C u+X*P)

theorem table_ok (σ : ℕ → K) (x : K) (l : Table) :
    ∃ P, Models σ x (fromTable l) P := by
  induction l with
  | nil => exact ⟨0,.nil⟩
  | cons a l ih =>
    obtain ⟨u,hu⟩ := load_ok σ x a
    obtain ⟨P,hP⟩ := ih
    exact ⟨_,.cons hu hP⟩

namespace Models

theorem atom (ha : Means σ x a u) : Models σ x [a] (C u) := by
  simpa using cons ha nil

theorem add (hs : Models σ x s P) (ht : Models σ x t Q) :
    Models σ x (padd s t) (P+Q) := by
  induction hs generalizing t Q with
  | nil => rw [padd,zero_add]; exact ht
  | @cons a s u P ha hs ih =>
    cases ht with
    | nil => rw [padd,add_zero]; exact cons ha hs
    | @cons b t v Q hb ht =>
      rw [padd,show C u+X*P+(C v+X*Q) = C (u+v)+X*(P+Q) by rw [map_add]; ring]
      exact cons (ha.add hb) (ih ht)

theorem cmul (ht : Models σ x t Q) (ha : Means σ x a u) :
    Models σ x (t.map (mul a)) (C u*Q) := by
  induction ht with
  | nil => rw [mul_zero]; exact nil
  | @cons b t v Q hb ht ih =>
    rw [show C u*(C v+X*Q) = C (u*v)+X*(C u*Q) by rw [map_mul]; ring]
    exact cons (ha.prod hb) ih

theorem prod (hs : Models σ x s P) (ht : Models σ x t Q) :
    Models σ x (pmul s t) (P*Q) := by
  induction hs with
  | nil => rw [zero_mul]; exact nil
  | @cons a s u P ha hs ih =>
    rw [pmul,show (C u+X*P)*Q = C u*Q+(C 0+X*(P*Q)) by rw [map_zero]; ring]
    exact (ht.cmul ha).add (cons .nil ih)

theorem eval (hs : Models σ x s P) (ha : Means σ x a u) :
    Means σ x (peval a s) (P.eval u) := by
  induction hs with
  | nil => rw [Polynomial.eval_zero]; exact .nil
  | cons hb _ ih =>
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X]
    exact hb.add (ha.prod ih)

theorem weighted (hs : Models σ x s P) (n : ℕ) :
    Models σ x (weight n s) ((n:K[X])*P+X*derivative P) := by
  induction hs generalizing n with
  | nil => simp; exact nil
  | @cons a s u P ha hs ih =>
    rw [weight,show (n:K[X])*(C u+X*P)+X*derivative (C u+X*P) =
      C ((n:K)*u)+X*((↑(n+1:ℕ):K[X])*P+X*derivative P) by
        simp [derivative_mul]; ring]
    exact cons (ha.smul n) (ih _)

theorem deriv (hs : Models σ x s P) : Models σ x (diff s) (derivative P) := by
  cases hs with
  | nil => rw [map_zero]; exact nil
  | cons ha ht => simpa [derivative_mul,diff] using ht.weighted 1

theorem coeff (hs : Models σ x s P) (n : ℕ) :
    Means σ x (atCoeff s n) (P.coeff n) := by
  induction hs generalizing n with
  | nil => rw [coeff_zero]; exact .nil
  | cons ha ht ih =>
    cases n with
    | zero => simpa [coeff_add,atCoeff] using ha
    | succ n => simpa [coeff_add,coeff_X_mul,atCoeff] using ih n

theorem degree (hs : Models σ x s P) {n : ℕ} (hn : s.length ≤ n+1) :
    P.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have h := hs.coeff i
  rw [atCoeff,List.getElem?_eq_none (by omega)] at h
  change Means σ x [] _ at h
  exact (show ∀ z : K, Means σ x [] z → z = 0 by intro z hz; cases hz; rfl) _ h

theorem zero [CharP K p] {l : Rules} (hs : Models σ x s P) (hl : Valid σ x l)
    (hp : p ≤ 2048) (he : s.all (check p l) = true) : P = 0 := by
  induction hs with
  | nil => rfl
  | cons ha ht ih =>
    rw [List.all_cons,Bool.and_eq_true] at he
    rw [ha.check_ok hl hp he.1,ih he.2,map_zero,mul_zero,add_zero]

end Models

end J2.Check.Wide
