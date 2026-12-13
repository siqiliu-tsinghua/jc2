module

public import J2.Check.Target
public import J2.Check.Derive

/-! # Exact arithmetic modulo verified polynomial relations

A representative stores a positive denominator and a sparse numerator.
Every change of representative requires an integer combination of known
zero polynomials. Factors are cancelled only with a nonvanishing proof.
-/

@[expose] public section
namespace J2.Check

abbrev Fraction := ℕ × Sum

namespace Fraction

def plus (p q : Fraction) : Fraction :=
  (p.1*q.1, add (times (1,q.1) p.2) (times (1,p.1) q.2))

def minus (p : Fraction) : Fraction := (p.1, times (1,-1) p.2)

def prod (p q : Fraction) : Fraction := (p.1*q.1, mul p.2 q.2)

def power (p : Fraction) : ℕ → Fraction
  | 0 => (1, [(1,1)])
  | n+1 => prod (power p n) p

def congruent (ps : List Sum) (p q : Fraction) (c : Cert) : Bool :=
  checks ps (0,1, (plus p (minus q)).2) c.1 c.2

end Fraction

variable {K : Type*} [Field K] [CharZero K] {σ : ℕ → K}
  {p q : Fraction} {x y : K} {ps : List Sum} {c : Cert}

structure Rep (σ : ℕ → K) (p : Fraction) (x : K) : Prop where
  nz : p.1 ≠ 0
  eqn : eval σ p.2 = p.1*x

namespace Rep

section
omit [CharZero K]

theorem var (σ : ℕ → K) (m : ℕ) : Rep σ (1,[(m,1)]) (value σ m) := by
  exact ⟨one_ne_zero,by simp [eval]⟩

theorem nat (σ : ℕ → K) (n : ℕ) : Rep σ (1,[(1,n)]) (n:K) := by
  exact ⟨one_ne_zero,by simp [eval,value_one]⟩

theorem neg (h : Rep σ p x) : Rep σ p.minus (-x) := by
  refine ⟨h.nz,?_⟩
  simp only [Fraction.minus,eval_times,value_one,h.eqn]
  push_cast
  ring

theorem add (h : Rep σ p x) (g : Rep σ q y) : Rep σ (p.plus q) (x+y) := by
  refine ⟨mul_ne_zero h.nz g.nz,?_⟩
  simp only [Fraction.plus,eval_add,eval_times,h.eqn,g.eqn,value_one]
  push_cast
  ring

theorem sub (h : Rep σ p x) (g : Rep σ q y) : Rep σ (p.plus q.minus) (x-y) :=
  by rw [sub_eq_add_neg]; exact h.add g.neg

theorem mul (h : Rep σ p x) (g : Rep σ q y) : Rep σ (p.prod q) (x*y) := by
  refine ⟨mul_ne_zero h.nz g.nz,?_⟩
  simp only [Fraction.prod,eval_mul,h.eqn,g.eqn,Nat.cast_mul]
  ring

theorem pow (h : Rep σ p x) (n : ℕ) : Rep σ (p.power n) (x^n) := by
  induction n with
  | zero => exact ⟨one_ne_zero,by simp [Fraction.power,eval,value_one]⟩
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul h

theorem zero {a : Sum} (h : Rep σ p x) (hx : x = 0)
    (he : p.2 = a) : eval σ a = 0 := by
  rw [← he,h.eqn,hx,mul_zero]

end

theorem reduce (h : Rep σ p x) (hs : Zeroes σ ps)
    (hn : q.1 ≠ 0) (he : Fraction.congruent ps p q c = true) : Rep σ q x := by
  have hh := hs.check (f := (0,1,(p.plus q.minus).2)) (lin := c.2) (c := c.1) he
  change eval σ (p.plus q.minus).2 = 0 at hh
  simp only [Fraction.plus,Fraction.minus,eval_add,eval_times,value_one,h.eqn] at hh
  push_cast at hh
  refine ⟨hn, mul_left_cancel₀ (Nat.cast_ne_zero.mpr h.nz) ?_⟩
  linear_combination -hh

theorem nonzero {n : ℕ} {a : ℤ} (h : Rep σ p x) (he : p.2 = [(n,a)])
    (hn : value σ n ≠ 0) (ha : a ≠ 0) : x ≠ 0 := by
  intro hx
  have hh := h.zero hx he
  rw [eval,eval,add_zero] at hh
  exact mul_ne_zero (Int.cast_ne_zero.mpr ha) hn hh

end Rep

omit [CharZero K] in
theorem Zeroes.cons {p : Sum} (h : Zeroes σ ps) (he : eval σ p = 0) :
    Zeroes σ (p::ps) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hq
  · exact he
  exact h _ hq

omit [CharZero K] in
theorem empty (σ : ℕ → K) : Zeroes σ [] := by simp [Zeroes]

def divide (n : ℕ) (ps : List Sum) (fresh : List Sum) (cs : List Cert) : Bool :=
  verify ps (fresh.map fun p => (0,1,times (n,1) p)) cs

theorem Zeroes.divide {m : ℕ} {fresh : List Sum} {cs : List Cert} (h : Zeroes σ ps)
    (hm : value σ m ≠ 0) (he : Check.divide m ps fresh cs = true) :
    Zeroes σ fresh := by
  intro p hp
  have hh := (h.verify (db := fresh.map fun p => (0,1,times (m,1) p)) he)
    _ (List.mem_map_of_mem hp)
  change eval σ (times (m,1) p) = 0 at hh
  rw [eval_times,Int.cast_one,one_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left hm

omit [CharZero K] in
theorem Rep.one (σ : ℕ → K) : Rep σ (1,[(1,1)]) (1:K) :=
  by simpa using Rep.nat σ 1

omit [CharZero K] in
theorem Rep.lit (σ : ℕ → K) (n : ℕ) [n.AtLeastTwo] : Rep σ (1,[(1,n)]) (ofNat(n) : K) :=
  by rw [← Nat.cast_ofNat (R := K) (n := n)]; exact Rep.nat σ n

theorem Zeroes.finish (h : Zeroes σ ps)
    (he : checks ps (0,1,[(1,1)]) c.1 c.2 = true) : False := by
  have hh := h.check he
  simp [form,eval,value_one] at hh

omit [CharZero K] in
theorem Rep.atom (σ : ℕ → K) (m : ℕ) (hp : Nat.Prime m) (he : σ m = x) :
    Rep σ (1,[(m,1)]) x := by
  rw [← he,← value_prime σ hp]
  exact Rep.var σ _

end J2.Check
