module

public import J2.Check.Filtered.Digits

/-! # Sparse products cut off at a proven nilpotence index -/

@[expose] public section
noncomputable section
namespace J2.Check.Filtered
open Polynomial Packed

structure Point (R : Type*) where
  z : R
  vars : ℕ → R

abbrev Key := ℕ × ℕ
abbrev Row := Key × Word
abbrev Table := List Row

def factor {R : Type*} [CommRing R] (e : Point R) (k : Key) : R :=
  e.z^k.1 * value e.vars k.2

def joinKey (m l : Key) : Key := (m.1+l.1,m.2*l.2)

def put (x : Row) (r : Table) (cont : Table → Table) : Table → Table
  | [] => x::r
  | y::s =>
    if x.1.1 < y.1.1 || (x.1.1 == y.1.1 && x.1.2 < y.1.2) then x::cont (y::s)
    else if x.1 == y.1 then (x.1,plus x.2 y.2)::cont s
    else y::put x r cont s

def merge : Table → Table → Table
  | [] => id
  | x::r => put x r (merge r)

def scale (d : ℕ) (m : Key) (a : Word) : Table → Table
  | [] => []
  | (l,b)::s =>
    let k := joinKey m l
    if k.1 < d then (k,prod a b)::scale d m a s else scale d m a s

def times (d : ℕ) : Table → Table → Table
  | [], _ => []
  | (m,a)::s, t => merge (scale d m a t) (times d s t)

def checkTable (p n : ℕ) (s : Table) := s.all fun t => test p n t.2

variable {R : Type*} [CommRing R] {e : Point R} {p n i j k d : ℕ}
    {s t : Table} {a b : Word} {m l : Key} {f g : R[X]}

theorem factor_join (e : Point R) (m l : Key) :
    factor e (joinKey m l) = factor e m * factor e l := by
  simp only [factor,joinKey,value_mul,pow_add]; ring

theorem factor_zero (hz : e.z^d = 0) (hl : d ≤ m.1) : factor e m = 0 := by
  rw [factor,pow_eq_zero_of_le hl hz,zero_mul]

inductive Holds (e : Point R) : Table → R[X] → Prop
  | nil : Holds e [] 0
  | cons {s : Table} {m : Key} {a : Word} {f g : R[X]} :
      Represents a f → Holds e s g → Holds e ((m,a)::s) (C (factor e m)*f+g)

namespace Holds

theorem atom (h : Represents a f) : Holds e [((0,1),a)] f := by
  simpa [factor,value_one] using cons (m := (0,1)) (e := e) h nil

theorem insert (h : Represents a f) (ht : Holds e t g) (u : Table → Table)
    (hu : ∀ {s z}, Holds e s z → Holds e (u s) (g+z))
    {w : R[X]} (hs : Holds e s w) :
    Holds e (put (m,a) t u s) (C (factor e m)*f+g+w) := by
  induction hs with
  | nil => rw [put,add_zero]; exact cons h ht
  | @cons q r b z l hb hl ih =>
    rw [put]
    split
    · rw [add_assoc]; exact cons h (hu (cons hb hl))
    split
    · rename_i he
      change (m == r) = true at he
      rw [beq_iff_eq] at he
      subst r
      rw [show C (factor e m)*f+g+(C (factor e m)*z+l) = C (factor e m)*(f+z)+(g+l) by ring]
      exact cons (h.add hb) (hu hl)
    rw [show C (factor e m)*f+g+(C (factor e r)*z+l) = C (factor e r)*z+(C (factor e m)*f+g+l)
      by ring]
    exact cons hb ih

theorem add (h : Holds e s f) (ht : Holds e t g) : Holds e (merge s t) (f+g) := by
  induction h generalizing t g with
  | nil => rw [zero_add]; exact ht
  | cons ha hs ih => exact insert ha hs _ (fun hh => ih hh) ht

theorem scaled (h : Holds e s f) (hz : e.z^d = 0) (ha : Represents a g) (m : Key) :
    Holds e (scale d m a s) (C (factor e m)*g*f) := by
  induction h with
  | nil => rw [mul_zero]; exact nil
  | @cons q r b z l hb hl ih =>
    rw [scale, mul_add]
    rw [show C (factor e m)*g*(C (factor e r)*z) = C (factor e (joinKey m r))*(g*z) by
      rw [factor_join,map_mul];ring]
    split
    · exact cons (ha.mul hb) ih
    rename_i hh
    rw [factor_zero hz (not_lt.mp hh),map_zero,zero_mul,zero_add]
    exact ih

theorem mul (h : Holds e s f) (hz : e.z^d = 0) (ht : Holds e t g) :
    Holds e (times d s t) (f*g) := by
  induction h with
  | nil => rw [zero_mul]; exact nil
  | @cons q r b z l hb hl ih =>
    rw [add_mul]
    exact (ht.scaled hz hb r).add ih

theorem vanish [CharP R p] (h : Holds e s f) (hp : p ≤ 64) (he : checkTable p n s = true) :
    Vanishes n f := by
  induction h with
  | nil => intro i _; exact coeff_zero _
  | cons ha _ ih =>
    rw [checkTable,List.all_cons,Bool.and_eq_true] at he
    intro i hi
    rw [coeff_add,coeff_C_mul,ha.zero hp he.1 i hi,ih he.2 i hi,mul_zero,add_zero]

end Holds

end J2.Check.Filtered
