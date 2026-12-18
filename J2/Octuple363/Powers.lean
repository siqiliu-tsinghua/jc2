module

public import J2.Octuple363.Scheme

/-! # The nine products used to read the rational angular series -/

@[expose] public section
noncomputable section
namespace J2.Octuple363
open Polynomial
open scoped Classical

open Fold (Series Kernel jacWeight scale)
variable {K : Type*} [Field K] {F G W : Series K} {k m n d t : ℕ}
variable {P Q R : Plane K} {u v : ℕ} {a : K} {X : ℕ → Plane K}

theorem lower_power (h : Lower u P) (n : ℕ) : Lower (n*u) (P^n) := by
  apply (h.pow n).mono
  push_cast; exact le_of_eq (by ring)

def raised (u : ℕ) (P : Plane K) (n : ℕ) := read (n*u) (P^n)

theorem raised_add (h : Lower u P) (r s : ℕ) :
    raised u P (r+s) = productRow (raised u P r) (raised u P s) := by
  funext i j
  rw [raised,add_mul,pow_add,read_product (lower_power h r) (lower_power h s)]
  rfl

def powers (P Q : Plane K) : Charts K
  | 0 => raised 56 P 1
  | 1 => raised 88 Q 1
  | 2 => raised 56 P 2
  | 3 => raised 56 P 3
  | 4 => raised 56 P 6
  | 5 => raised 56 P 9
  | 6 => raised 56 P 12
  | 7 => raised 88 Q 2
  | 8 => raised 88 Q 4
  | 9 => raised 88 Q 6
  | _ => raised 88 Q 8

def chartList (P Q : Plane K) (X : ℕ → Plane K) (z : K) : Charts K := fun t =>
  if t ≤ 1 then powers P Q t else
  if t ≤ 10 then clip 4 (powers P Q t) else
  if t ≤ 14 then clip (t-10) (read (8+8*(t-10)) (X (t-10))) else
  fun k m => if t = 15 ∧ k = 1 ∧ m = 3 then z else 0

theorem powers_cone (P Q : Plane K) (ht : t ≤ 10) : Cone (powers P Q t) := by
  interval_cases t <;> exact read_cone _ _

theorem chart_same (ht : t ≤ 10) (hn : n ≤ 4) :
    Same n (chartList P Q X a t) (powers P Q t) := by
  have h := powers_cone P Q ht
  rw [chartList]; split
  · exact h.same n
  exact h.same_clip hn

theorem chart_link (hp : Lower 56 P) (hq : Lower 88 Q) (ht : 2 ≤ t) (hu : t ≤ 10)
    (hc : Cut 4 k m) :
    chartList P Q X a t k m = productRow (chartList P Q X a (pair t).1)
      (chartList P Q X a (pair t).2) k m := by
  have h : powers P Q t = productRow (powers P Q (pair t).1) (powers P Q (pair t).2) := by
    interval_cases t
    · exact raised_add hp 1 1
    · exact raised_add hp 2 1
    · exact raised_add hp 3 3
    · exact raised_add hp 6 3
    · exact raised_add hp 6 6
    · exact raised_add hq 1 1
    · exact raised_add hq 2 2
    · exact raised_add hq 4 2
    · exact raised_add hq 4 4
  have ht' : (pair t).1 ≤ 10 ∧ (pair t).2 ≤ 10 := by interval_cases t <;> decide
  rw [product_clip (chart_same ht'.1 le_rfl) (chart_same ht'.2 le_rfl) hc,
    ((chart_same hu le_rfl) k m).2.2 hc,h]

theorem chart_rows (hn : 1 ≤ n) (hn' : n ≤ 4) :
    Same n (chartList P Q X a (2+n)) (raised 56 P (3*n)) ∧
    Same n (chartList P Q X a (6+n)) (raised 88 Q (2*n)) ∧
    Same n (chartList P Q X a (10+n)) (read (8+8*n) (X n)) := by
  have hl := chart_same (P := P) (Q := Q) (X := X) (a := a)
    (by omega : 2+n ≤ 10) hn'
  have hr := chart_same (P := P) (Q := Q) (X := X) (a := a)
    (by omega : 6+n ≤ 10) hn'
  refine ⟨by interval_cases n <;> exact hl,by interval_cases n <;> exact hr,?_⟩
  rw [chartList,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left]
  exact (read_cone _ _).same_clip le_rfl

end J2.Octuple363
