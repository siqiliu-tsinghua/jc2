module

public import J2.Check.Lanes.Cell

/-! # Sparse polynomials whose coefficients encode two additional indeterminates -/

@[expose] public section
namespace J2.Check.Lanes

abbrev Item := ℕ × Cell
abbrev Expr := List Item
abbrev Codes := List (ℕ × List ℕ)

def loadBase (radix : ℕ) (l : Codes) : Expr := l.map fun t => (t.1,Cell.readBase radix t.2)

abbrev load := loadBase 64

def insertRow (x : Item) (p : Expr) (f : Expr → Expr) : Expr → Expr
  | [] => x::p
  | y::q =>
    if x.1 < y.1 then x::f (y::q)
    else if x.1 == y.1 then (x.1,x.2.plus y.2)::f q
    else y::insertRow x p f q

def merge : Expr → Expr → Expr
  | [] => id
  | x::p => insertRow x p (merge p)

def scale (m : ℕ) (a : Cell) (s : Expr) : Expr :=
  s.map fun t => (m*t.1,a.prod t.2)

def mul : Expr → Expr → Expr
  | [], _ => []
  | (m,a)::s, t => merge (scale m a t) (mul s t)

def vanish (p : ℕ) (s : Expr) := s.all fun t => t.2.test p

variable {K : Type*} [Field K] {x y u v : K} {σ : ℕ → K} {a b : Cell}
    {s t : Expr} {m n p : ℕ}

inductive Means (σ : ℕ → K) (x y : K) : Expr → K → Prop
  | nil : Means σ x y [] 0
  | cons {s : Expr} {m : ℕ} {a : Cell} {u v : K} :
      Cell.Encodes x y a u → Means σ x y s v → Means σ x y ((m,a)::s) (value σ m*u+v)

namespace Means

theorem single (h : Cell.Encodes x y a u) (m : ℕ) :
    Means σ x y [(m,a)] (value σ m*u) := by
  simpa using cons (σ := σ) (m := m) h nil

theorem atom (h : Cell.Encodes x y a u) : Means σ x y [(1,a)] u := by
  simpa [value_one] using single (σ := σ) h 1

theorem insert (h : Cell.Encodes x y a u) (ht : Means σ x y t v) (f : Expr → Expr)
    (hf : ∀ {s z}, Means σ x y s z → Means σ x y (f s) (v+z))
    {w : K} (hs : Means σ x y s w) :
    Means σ x y (insertRow (m,a) t f s) (value σ m*u+v+w) := by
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

theorem add (h : Means σ x y s u) (ht : Means σ x y t v) :
    Means σ x y (merge s t) (u+v) := by
  induction h generalizing t v with
  | nil => rw [zero_add]; exact ht
  | cons ha hs ih => exact insert ha hs _ (fun hh => ih hh) ht

theorem times (h : Means σ x y s u) (ha : Cell.Encodes x y a v) (m : ℕ) :
    Means σ x y (scale m a s) (value σ m*v*u) := by
  induction h with
  | nil => rw [mul_zero]; exact nil
  | @cons q n b z l hb hl ih =>
    have he := cons (m := m*n) (ha.mul hb) ih
    rw [value_mul,show value σ m*value σ n*(v*z)+value σ m*v*l =
      value σ m*v*(value σ n*z+l) by ring] at he
    exact he

theorem prod (h : Means σ x y s u) (ht : Means σ x y t v) :
    Means σ x y (mul s t) (u*v) := by
  induction h with
  | nil => rw [zero_mul]; exact nil
  | @cons q n b z l hb hl ih =>
    rw [add_mul]
    exact (ht.times hb n).add ih

theorem zero_byte [CharP K p] (h : Means σ x y s u) (hp : p ≤ 256)
    (he : vanish p s = true) : u = 0 := by
  induction h with
  | nil => rfl
  | cons ha _ ih =>
    rw [vanish,List.all_cons,Bool.and_eq_true] at he
    rw [ha.zero_byte hp he.1,ih he.2,mul_zero,zero_add]

theorem zero [CharP K p] (h : Means σ x y s u) (hp : p ≤ 64)
    (he : vanish p s = true) : u = 0 :=
  h.zero_byte (by omega) he

end Means

theorem load_base_ok (σ : ℕ → K) (x y : K) (radix : ℕ) (l : Codes) :
    ∃ u, Means σ x y (loadBase radix l) u := by
  induction l with
  | nil => exact ⟨0,.nil⟩
  | cons t l ih =>
    obtain ⟨u,hu⟩ := Cell.read_base_ok x y radix t.2
    obtain ⟨v,hv⟩ := ih
    exact ⟨_,.cons hu hv⟩

theorem load_ok (σ : ℕ → K) (x y : K) (l : Codes) : ∃ u, Means σ x y (load l) u :=
  load_base_ok σ x y 64 l

end J2.Check.Lanes
