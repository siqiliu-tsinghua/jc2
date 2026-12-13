module

public import J2.Check.Sparse

/-!
# Checked substitution and linear combinations

A fact (x,d,p) means d times the monomial x equals p. For x=0 this
records a polynomial consequence. The denominator supplied for a row
serves only as an optimization. When a product does not divide it,
the unexpanded term is used instead.
-/

@[expose] public section
namespace J2.Check

abbrev Fact := ℕ × ℕ × Sum
abbrev Book := List Fact
abbrev Pair := ℕ × ℕ × ℤ
abbrev Row := List Pair
abbrev Combo := List (ℕ × Term)

def form (f : Fact) : Sum :=
  if f.1 == 0 then f.2.2 else add [(f.1,-(f.2.1:ℤ))] f.2.2

def lookup (x : ℕ) : Book → ℕ × Sum
  | [] => (1,[(x,1)])
  | (y,d,p)::db => if x == y then (d,p) else lookup x db

def product (d : ℕ) (a : ℤ) (p q : ℕ × Sum) (x y : ℕ) : Sum :=
  let m := p.1*q.1
  if d % m == 0 then times (1,a*(d/m:ℕ)) (mul p.2 q.2)
  else [(x*y,a*d)]

def expand (db : Book) (d : ℕ) : Row → Sum
  | [] => []
  | (x,y,a)::r => add (product d a (lookup x db) (lookup y db) x y) (expand db d r)

def combine (ps : List Sum) : Combo → Sum
  | [] => []
  | (i,t)::xs => add (times t (ps[i]?.getD [])) (combine ps xs)

def checks (ps : List Sum) (f : Fact) (c : ℤ) (lin : Combo) : Bool :=
  c != 0 && (add (times (1,-c) (form f)) (combine ps lin)).isEmpty

variable {K : Type*} [Field K] (σ : ℕ → K)

def Holds (db : Book) := ∀ f ∈ db, eval σ (form f) = 0

def rowValue (r : Row) : K := (r.map fun t => (t.2.2:K)*value σ t.1*value σ t.2.1).sum

theorem eval_form (x d : ℕ) (p : Sum) :
    eval σ (form (x,d,p)) = eval σ p - (d:K)*value σ x := by
  by_cases hx : x = 0
  · simp [form,hx,value]
  simp only [form,beq_iff_eq,ite_eq_right hx,eval_add,eval,Int.cast_neg,Int.cast_natCast]
  ring

variable {σ}

theorem Holds.lookup {db : Book} (h : Holds σ db) (x : ℕ) :
    eval σ (Check.lookup x db).2 = ((Check.lookup x db).1:K)*value σ x := by
  induction db with
  | nil => simp [Check.lookup,eval]
  | cons f db ih =>
    obtain ⟨y,d,p⟩ := f
    rw [Check.lookup]
    simp only [beq_iff_eq]
    split
    · subst y
      have he := h _ List.mem_cons_self
      rwa [eval_form,sub_eq_zero] at he
    · exact ih fun g hg => h g (List.mem_cons_of_mem _ hg)

theorem eval_product {p q : ℕ × Sum} {x y : ℕ} (d : ℕ) (a : ℤ)
    (hp : eval σ p.2 = (p.1:K)*value σ x) (hq : eval σ q.2 = (q.1:K)*value σ y) :
    eval σ (product d a p q x y) = d*((a:K)*value σ x*value σ y) := by
  simp only [product,beq_iff_eq]
  split
  · rename_i he
    rw [eval_times,eval_mul,hp,hq,value_one]
    have hv := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero he)
    have h := congrArg (Nat.cast (R := K)) hv
    rw [Nat.cast_mul,Nat.cast_mul] at h
    rw [Int.cast_mul,Int.cast_natCast]
    linear_combination a*value σ x*value σ y*h
  · rw [eval,eval,value_mul,Int.cast_mul,Int.cast_natCast]
    ring

theorem Holds.expand {db : Book} (h : Holds σ db) (d : ℕ) (r : Row) :
    eval σ (Check.expand db d r) = (d:K)*rowValue σ r := by
  induction r with
  | nil => simp [Check.expand,eval,rowValue]
  | cons t r ih =>
    obtain ⟨x,y,a⟩ := t
    rw [Check.expand,eval_add,eval_product _ _ (h.lookup x) (h.lookup y),ih]
    simp only [rowValue,List.map_cons,List.sum_cons,mul_add]

def Zeroes (σ : ℕ → K) (ps : List Sum) := ∀ p ∈ ps, eval σ p = 0

theorem Zeroes.combine {ps : List Sum} (h : Zeroes σ ps) (lin : Combo) :
    eval σ (Check.combine ps lin) = 0 := by
  induction lin with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨i,m,a⟩ := t
    rw [Check.combine,eval_add,eval_times,ih,add_zero]
    rcases hi : ps[i]? with _|p
    · simp [eval]
    · rw [Option.getD_some,h p (List.mem_of_getElem? hi),mul_zero]

theorem Zeroes.check [CharZero K] {ps : List Sum} {f : Fact} {c : ℤ} {lin : Combo}
    (h : Zeroes σ ps) (he : checks ps f c lin = true) : eval σ (form f) = 0 := by
  simp only [checks,Bool.and_eq_true,bne_iff_ne,List.isEmpty_iff] at he
  have hf := congrArg (eval σ) he.2
  rw [eval_add,eval_times,h.combine,eval,add_zero,value_one,mul_one,Int.cast_neg] at hf
  exact (mul_eq_zero.mp hf).resolve_left (neg_ne_zero.mpr (Int.cast_ne_zero.mpr he.1))

end J2.Check
