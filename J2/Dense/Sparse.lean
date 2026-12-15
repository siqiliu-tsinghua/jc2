module

public import J2.Dense.Arithmetic
public import J2.Check.Labels

/-! # Sparse polynomials with coefficients computed modulo a verified relation -/

@[expose] public section
noncomputable section
namespace J2.Dense

namespace Sparse

abbrev Item := ℕ × ℕ
abbrev Expr := List Item

def insertRow (r : Rules) (x : Item) (p : Expr) (f : Expr → Expr) : Expr → Expr
  | [] => x::p
  | y::q =>
    if x.1 < y.1 then x::f (y::q)
    else if x.1 == y.1 then (x.1,r.plus x.2 y.2)::f q
    else y::insertRow r x p f q

def merge (r : Rules) : Expr → Expr → Expr
  | [] => id
  | x::p => insertRow r x p (merge r p)

def scale (r : Rules) (m : ℕ) (a : ℕ) (s : Expr) : Expr :=
  s.map fun t => (m*t.1,r.prod a t.2)

def mul (r : Rules) : Expr → Expr → Expr
  | [], _ => []
  | (m,a)::s, t => merge r (scale r m a t) (mul r s t)

def vanish (s : Expr) := s.all fun t => t.2 == 0

variable {K : Type*} [Field K] {x y u v : K} {σ : ℕ → K} {a b : ℕ}
    {s t : Expr} {m n p : ℕ}

inductive Rep (σ : ℕ → K) (x : K) : Expr → K → Prop
  | nil : Rep σ x [] 0
  | cons {s : Expr} {m : ℕ} {a : ℕ} {u v : K} :
      Means x a u → Rep σ x s v → Rep σ x ((m,a)::s) (Check.value σ m*u+v)

namespace Rep

theorem single (h : Means x a u) (m : ℕ) :
    Rep σ x [(m,a)] (Check.value σ m*u) := by
  simpa using cons (σ := σ) (m := m) h nil

theorem atom (h : Means x a u) : Rep σ x [(1,a)] u := by
  simpa [Check.value_one] using single (σ := σ) h 1

variable {r : Rules} [CharP K r.prime] (hr : r.Valid x)
include hr

theorem insert (h : Means x a u) (ht : Rep σ x t v) (f : Expr → Expr)
    (hf : ∀ {s z}, Rep σ x s z → Rep σ x (f s) (v+z))
    {w : K} (hs : Rep σ x s w) :
    Rep σ x (insertRow r (m,a) t f s) (Check.value σ m*u+v+w) := by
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
      rw [show Check.value σ m*u+v+(Check.value σ m*z+l) = Check.value σ m*(u+z)+(v+l) by ring]
      exact cons (Rules.plus_ok hr h hb) (hf hl)
    rw [show Check.value σ m*u+v+(Check.value σ n*z+l) = Check.value σ n*z+(Check.value σ m*u+v+l) by ring]
    exact cons hb ih

theorem add (h : Rep σ x s u) (ht : Rep σ x t v) :
    Rep σ x (merge r s t) (u+v) := by
  induction h generalizing t v with
  | nil => rw [zero_add]; exact ht
  | cons ha hs ih => exact insert hr ha hs _ (fun hh => ih hh) ht

theorem times (h : Rep σ x s u) (ha : Means x a v) (m : ℕ) :
    Rep σ x (scale r m a s) (Check.value σ m*v*u) := by
  induction h with
  | nil => rw [mul_zero]; exact nil
  | @cons q n b z l hb hl ih =>
    have he := cons (m := m*n) (Rules.prod_ok hr ha hb) ih
    rw [Check.value_mul,show Check.value σ m*Check.value σ n*(v*z)+Check.value σ m*v*l =
      Check.value σ m*v*(Check.value σ n*z+l) by ring] at he
    exact he

theorem prod (h : Rep σ x s u) (ht : Rep σ x t v) :
    Rep σ x (mul r s t) (u*v) := by
  induction h with
  | nil => rw [zero_mul]; exact nil
  | @cons q n b z l hb hl ih =>
    rw [add_mul]
    exact add hr (times hr ht hb n) ih

omit hr [CharP K r.prime] in
theorem zero (h : Rep σ x s u) (he : vanish s = true) : u = 0 := by
  induction h with
  | nil => rfl
  | @cons q m a v w ha _ ih =>
    rw [vanish,List.all_cons,Bool.and_eq_true,beq_iff_eq] at he
    have ht : a = 0 := he.1
    subst a
    rw [ha.zero,ih he.2,mul_zero,zero_add]

end Rep
end Sparse

end J2.Dense
