module

public import J2.Check.Lanes.Multiple

/-! # Sparse expressions with a distinguished parameter and a polynomial relation -/

@[expose] public section
namespace J2.Check.Lanes.Multiple
open Packed

abbrev Item := ℕ × Word
abbrev Expr := List Item

def insertRow (x : Item) (p : Expr) (f : Expr → Expr) : Expr → Expr
  | [] => x::p
  | y::q =>
    if x.1 < y.1 then x::f (y::q)
    else if x.1 == y.1 then (x.1,plus x.2 y.2)::f q
    else y::insertRow x p f q

def merge : Expr → Expr → Expr
  | [] => id
  | x::p => insertRow x p (merge p)

def scale (m : ℕ) (a : Word) (s : Expr) : Expr :=
  s.map fun t => (m*t.1,prod a t.2)

def mul : Expr → Expr → Expr
  | [], _ => []
  | (m,a)::s, t => merge (scale m a t) (mul s t)

def vanish (c : Plan) (p : ℕ) (s : Expr) := s.all fun t => check c p t.2

variable {K : Type*} [Field K] {x u v : K} {σ : ℕ → K} {a b : Word}
    {s t : Expr} {m n p : ℕ}

inductive Means (σ : ℕ → K) (x : K) : Expr → K → Prop
  | nil : Means σ x [] 0
  | cons {s : Expr} {m : ℕ} {a : Word} {u v : K} :
      Encodes x a u → Means σ x s v → Means σ x ((m,a)::s) (value σ m*u+v)

namespace Means

theorem single (h : Encodes x a u) (m : ℕ) :
    Means σ x [(m,a)] (value σ m*u) := by
  simpa using cons (σ := σ) (m := m) h nil

theorem atom (h : Encodes x a u) : Means σ x [(1,a)] u := by
  simpa [value_one] using single (σ := σ) h 1

theorem insert (h : Encodes x a u) (ht : Means σ x t v) (f : Expr → Expr)
    (hf : ∀ {s z}, Means σ x s z → Means σ x (f s) (v+z))
    {w : K} (hs : Means σ x s w) :
    Means σ x (insertRow (m,a) t f s) (value σ m*u+v+w) := by
  induction hs with
  | nil => rw [insertRow,add_zero]; exact cons h ht
  | @cons q n b z l hb hl ih =>
    rw [insertRow]
    split
    · rw [add_assoc]
      exact cons h (hf (cons hb hl))
    split
    · rename_i he
      change (m == n) = true at he
      rw [beq_iff_eq] at he
      subst n
      rw [show value σ m*u+v+(value σ m*z+l) = value σ m*(u+z)+(v+l) by ring]
      exact cons (h.add hb) (hf hl)
    rw [show value σ m*u+v+(value σ n*z+l) = value σ n*z+(value σ m*u+v+l) by ring]
    exact cons hb ih

theorem add (h : Means σ x s u) (ht : Means σ x t v) :
    Means σ x (merge s t) (u+v) := by
  induction h generalizing t v with
  | nil => rw [zero_add]; exact ht
  | cons ha hs ih => exact insert ha hs _ (fun hh => ih hh) ht

theorem times (h : Means σ x s u) (ha : Encodes x a v) (m : ℕ) :
    Means σ x (scale m a s) (value σ m*v*u) := by
  induction h with
  | nil => rw [mul_zero]; exact nil
  | @cons q n b z l hb hl ih =>
    have he := cons (m := m*n) (ha.mul hb) ih
    rw [value_mul,show value σ m*value σ n*(v*z)+value σ m*v*l =
      value σ m*v*(value σ n*z+l) by ring] at he
    exact he

theorem prod (h : Means σ x s u) (ht : Means σ x t v) :
    Means σ x (mul s t) (u*v) := by
  induction h with
  | nil => rw [zero_mul]; exact nil
  | @cons q n b z l hb hl ih =>
    rw [add_mul]
    exact (ht.times hb n).add ih

theorem zero [CharP K p] {c : Plan} (h : Means σ x s u) (hc : Encodes x c.modulus 0)
    (hp : p ≤ 256) (he : vanish c p s = true) : u = 0 := by
  induction h with
  | nil => rfl
  | cons ha _ ih =>
    rw [vanish,List.all_cons,Bool.and_eq_true] at he
    rw [Multiple.zero hc ha hp he.1,ih he.2,mul_zero,zero_add]

end Means

/-- Input literals use one byte per coefficient. -/
def read : ℕ → ℕ → Word
  | 0, _ => lit 0
  | n+1, i => if i == 0 then lit 0
    else plus (lit (i%256)) (Packed.prod indet (read n (i/256)))

def digits (k : ℕ) : ℕ → ℕ → Check.Sum
  | 0, _ => []
  | n+1, i => if i == 0 then []
    else emit 1 (i%256:ℕ) (times (k,1) (digits k n (i/256)))

theorem read_ok (σ : ℕ → K) (k n i : ℕ) :
    Encodes (value σ k) (read n i) (eval σ (digits k n i)) := by
  induction n generalizing i with
  | zero => exact word_zero _
  | succ n ih =>
    rw [read,digits]
    split
    · exact word_zero _
    rw [eval_emit,eval_times,Int.cast_one,one_mul,Int.cast_natCast,value_one,mul_one]
    exact (constant _ _).add ((variable_word _).mul (ih _))

def load (l : Codes) : Expr := l.map fun t => (t.1,read 32 t.2)
def unpack (k : ℕ) (l : Codes) : Check.Sum :=
  foldSums (l.map fun t => times (t.1,1) (digits k 32 t.2))

theorem load_ok (σ : ℕ → K) (k : ℕ) (l : Codes) :
    Means σ (value σ k) (load l) (eval σ (unpack k l)) := by
  induction l with
  | nil => exact .nil
  | cons t l ih =>
    rw [unpack,List.map_cons,foldSums,eval_add,eval_times,Int.cast_one,one_mul]
    exact .cons (read_ok σ k 32 t.2) ih

end J2.Check.Lanes.Multiple
