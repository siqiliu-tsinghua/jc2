module

public import J2.Check.Modular

/-! # Carry-free integer evaluation of polynomials over a prime field

A pair stores the value of a polynomial with natural coefficients at a
fixed base and at one. The second value bounds every coefficient. The
test below checks that this bound is strictly below the base before
reading off any digit. This lets the kernel multiply coefficient vectors
by ordinary natural-number multiplication.
-/

@[expose] public section
namespace J2.Check.Packed
open Polynomial

def base : ℕ := 2^64
abbrev Word := ℕ × ℕ

def lit (a : ℕ) : Word := (a,a)
def indet : Word := (base,1)
def plus (a b : Word) : Word := (a.1+b.1,a.2+b.2)
def prod (a b : Word) : Word := (a.1*b.1,a.2*b.2)

def divisible (p : ℕ) : ℕ → ℕ → Bool
  | 0, a => a == 0
  | n+1, a => a == 0 || (a%base%p == 0 && divisible p n (a/base))

def check (p : ℕ) (a : Word) := a.2 < base && divisible p 96 a.1

variable {K : Type*} [Field K] {t u v : K} {a b : Word} {p : ℕ}

def Encodes (t : K) (a : Word) (u : K) : Prop :=
  ∃ f : Polynomial ℕ, f.eval base = a.1 ∧ f.eval 1 = a.2 ∧ f.eval₂ (Nat.castRingHom K) t = u

theorem constant (t : K) (i : ℕ) : Encodes t (lit i) i :=
  ⟨Polynomial.C i,by simp [lit],by simp [lit],by simp⟩

theorem variable_word (t : K) : Encodes t indet t := ⟨X,eval_X,eval_X,eval₂_X _ _⟩

theorem Encodes.add (ha : Encodes t a u) (hb : Encodes t b v) : Encodes t (plus a b) (u+v) := by
  obtain ⟨f,h₁,h₂,rfl⟩ := ha
  obtain ⟨g,s,s',rfl⟩ := hb
  exact ⟨f+g,by rw [Polynomial.eval_add,h₁,s]; rfl,by rw [Polynomial.eval_add,h₂,s']; rfl,eval₂_add _ _⟩

theorem Encodes.mul (ha : Encodes t a u) (hb : Encodes t b v) : Encodes t (prod a b) (u*v) := by
  obtain ⟨f,h,h',rfl⟩ := ha
  obtain ⟨g,s,s',rfl⟩ := hb
  exact ⟨f*g,by rw [Polynomial.eval_mul,h,s]; rfl,by rw [Polynomial.eval_mul,h',s']; rfl,eval₂_mul _ _⟩

theorem split (f : Polynomial ℕ) : ∃ i g, f = C i+X*g := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨i,f,rfl⟩ := hf
    obtain ⟨j,g,rfl⟩ := hg
    refine ⟨i+j,f+g,?_⟩
    rw [map_add]; ring
  | monomial n i =>
    rw [← C_mul_X_pow_eq_monomial]
    cases n with
    | zero => exact ⟨i,0,by simp⟩
    | succ n => exact ⟨0,C i*X^n,by rw [map_zero,pow_succ]; ring⟩

theorem base_zero (f : Polynomial ℕ) (h : f.eval base = 0) : f = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.eval_add,Nat.add_eq_zero_iff] at h
    rw [hf h.1,hg h.2,zero_add]
  | monomial n i =>
    rw [← C_mul_X_pow_eq_monomial,Polynomial.eval_mul,eval_C,eval_pow,eval_X] at h
    have := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (by decide : base ≠ 0))
    simp [this]

variable [CharP K p]

theorem eval_zero (t : K) (f : Polynomial ℕ) {n : ℕ}
    (h : f.eval 1 < base) (hd : divisible p n (f.eval base) = true) :
    f.eval₂ (Nat.castRingHom K) t = 0 := by
  induction n generalizing f with
  | zero =>
    rw [divisible,beq_iff_eq] at hd
    rw [base_zero f hd,eval₂_zero]
  | succ n ih =>
    rw [divisible,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,beq_iff_eq] at hd
    rcases hd with hd|⟨hr,hd⟩
    · rw [base_zero f hd,eval₂_zero]
    obtain ⟨i,g,rfl⟩ := split f
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,one_mul] at h
    have hi : i < base := by omega
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hi] at hr
    rw [Polynomial.eval_add,eval_C,Polynomial.eval_mul,eval_X,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hi,zero_add] at hd
    have hv : (i:K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr (Nat.dvd_of_mod_eq_zero hr)
    rw [eval₂_add,eval₂_C,eval₂_mul,ih g (by omega) hd,mul_zero,add_zero]
    exact hv

theorem Encodes.zero (ha : Encodes t a u) (he : check p a = true) : u = 0 := by
  obtain ⟨f,h₁,h₂,rfl⟩ := ha
  rw [check,Bool.and_eq_true,decide_eq_true_eq,← h₁,← h₂] at he
  exact eval_zero t f he.1 he.2

end J2.Check.Packed

namespace J2.Check.Packed

/-! A second, compact base is used only for the input literals.
Each literal represents a univariate polynomial of degree below 64. -/

def read : ℕ → ℕ → Word
  | 0, _ => lit 0
  | n+1, i => if i == 0 then lit 0
    else plus (lit (i%64)) (prod indet (read n (i/64)))

def digits (k : ℕ) : ℕ → ℕ → Check.Sum
  | 0, _ => []
  | n+1, i => if i == 0 then []
    else emit 1 (i%64:ℕ) (times (k,1) (digits k n (i/64)))

abbrev Codes := List (ℕ × ℕ)
abbrev Database := List (ℕ × Codes)

def unpack (k : ℕ) (l : Codes) : Check.Sum :=
  foldSums (l.map fun x => times (x.1,1) (digits k 64 x.2))

def book (k : ℕ) (db : Database) : Book :=
  db.map fun r => (r.1,1,unpack k r.2)

variable {K : Type*} [Field K] {σ : ℕ → K} {t : K} {k : ℕ} {db : Database}

theorem word_zero (t : K) : Encodes t (lit 0) 0 := by simpa using constant t 0

theorem word_one (t : K) : Encodes t (lit 1) 1 := by simpa using constant t 1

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

def Knows (σ : ℕ → K) (k : ℕ) (db : Database) :=
  ∀ r ∈ db, eval σ (unpack k r.2) = value σ r.1

theorem Knows.of_book (hb : Holds σ (book k db)) : Knows σ k db := by
  intro r hr
  have hh := hb (r.1,1,unpack k r.2) (List.mem_map_of_mem (f := fun q : ℕ × Codes =>
    (q.1,1,unpack k q.2)) hr)
  rwa [eval_form,Nat.cast_one,one_mul,sub_eq_zero] at hh

theorem Knows.append {bs : Database} (h : Knows σ k db) (h' : Knows σ k bs) :
    Knows σ k (db++bs) := fun r hr => (List.mem_append.mp hr).elim (h r) (h' r)

theorem unpack_cons (σ : ℕ → K) (k j u : ℕ) (s : Codes) :
    eval σ (unpack k ((j,u)::s)) =
      value σ j * eval σ (digits k 64 u) + eval σ (unpack k s) := by
  rw [unpack,List.map_cons,foldSums,eval_add,eval_times,Int.cast_one,one_mul]
  rfl

end J2.Check.Packed
