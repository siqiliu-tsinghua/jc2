module

public import J2.Check.PackedRow
public import J2.Check.Labels

/-! # Arithmetic expressions over a single characteristic nineteen parameter -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Cert
open Check Check.Packed

inductive Form
  | num (z : ℤ)
  | word (w : ℕ)
  | input (i : ℕ)
  | plus (u v : Form)
  | prod (u v : Form)

instance : Add Form := ⟨Form.plus⟩
instance : Mul Form := ⟨Form.prod⟩
instance : Neg Form := ⟨fun x => Form.num (-1)*x⟩
instance : Sub Form := ⟨fun x y => x + -y⟩
instance (n : ℕ) : OfNat Form n := ⟨Form.num n⟩

namespace Form

def power (f : Form) : ℕ → Form
  | 0 => 1
  | n+1 => f*power f n

def total (f : ℕ → Form) : ℕ → Form
  | 0 => 0
  | n+1 => f n + total f n

def compile : Form → Expr
  | .num z => if z%19 = 0 then [] else [(1,lit (z%19).toNat)]
  | .word w => if w = 0 then [] else [(1,read 128 w)]
  | .input i => [(label (i+1),lit 1)]
  | .plus a b => merge a.compile b.compile
  | .prod a b => mul a.compile b.compile

def test (a : Form) : Bool :=
  a.compile.all fun t => t.2.2 < base && divisible 19 192 t.2.1

variable {K : Type*} [Field K] {σ : ℕ → K} {u : K} {s : Expr}

def eval (σ : ℕ → K) : Form → K
  | .num z => z
  | .word w => Check.eval σ (digits (label 0) 128 w)
  | .input i => value σ (label (i+1))
  | .plus a b => eval σ a + eval σ b
  | .prod a b => eval σ a * eval σ b

@[simp] theorem eval_num (z : ℤ) : eval σ (.num z) = (z:K) := rfl
@[simp] theorem eval_ofNat (n : ℕ) : eval σ (OfNat.ofNat n) = (n:K) := Int.cast_natCast _
@[simp] theorem eval_add (a b : Form) : eval σ (a+b) = eval σ a+eval σ b := rfl
@[simp] theorem eval_mul (a b : Form) : eval σ (a*b) = eval σ a*eval σ b := rfl
@[simp] theorem eval_neg (a : Form) : eval σ (-a) = -eval σ a := by
  change ((-1:ℤ):K)*eval σ a = _
  simp
@[simp] theorem eval_sub (a b : Form) : eval σ (a-b) = eval σ a-eval σ b := by
  change eval σ (a+ -b) = _
  rw [eval_add,eval_neg,sub_eq_add_neg]

@[simp] theorem eval_power (f : Form) (n : ℕ) : eval σ (power f n) = eval σ f^n := by
  induction n with
  | zero => rw [power,eval_ofNat,Nat.cast_one,pow_zero]
  | succ n ih => rw [power,eval_mul,ih,pow_succ']

@[simp] theorem eval_total (f : ℕ → Form) (n : ℕ) :
    eval σ (total f n) = ∑ i ∈ Finset.range n, eval σ (f i) := by
  induction n with
  | zero => rw [total,eval_ofNat,Nat.cast_zero,Finset.sum_range_zero]
  | succ n ih => rw [total,eval_add,ih,Finset.sum_range_succ,add_comm]

variable [CharP K 19]

theorem sound (σ : ℕ → K) (a : Form) : Means σ (label 0) a.compile (eval σ a) := by
  induction a with
  | num z =>
    rw [compile,eval_num,← char_cast (K := K) (p := 19) (by decide) z,Nat.cast_ofNat]
    split
    next h => rw [h,Int.toNat_zero,Nat.cast_zero]; rfl
    simpa only [value_one,one_mul] using
      Means.atom (σ := σ) (k := label 0) 1 (constant _ (z%19).toNat)
  | word w =>
    rw [compile,eval]
    split
    next h => subst w; rfl
    simpa only [value_one,one_mul] using Means.atom 1 (read_ok σ (label 0) 128 w)
  | input i =>
    simpa only [compile,eval,mul_one] using
      Means.atom (σ := σ) (k := label 0) (label (i+1)) (word_one _)
  | plus _ _ ha hb => exact ha.merge hb
  | prod _ _ ha hb => exact ha.mul hb

theorem checked (σ : ℕ → K) {a : Form} (ha : a.test = true) : eval σ a = 0 := by
  suffices ∀ {s u}, Means σ (label 0) s u →
      (s.all fun t => t.2.2 < base && divisible 19 192 t.2.1) = true → u = 0 from
    this (sound σ a) ha
  intro s u h
  induction s generalizing u with
  | nil => exact fun _ => h
  | cons t s ih =>
    obtain ⟨n,w⟩ := t
    obtain ⟨x,y,⟨f,h₁,h₂,rfl⟩,hy,rfl⟩ := h
    intro ht
    rw [List.all_cons,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
    rw [eval_zero (value σ (label 0)) f (p := 19)
      (by rw [h₂]; exact ht.1.1) (n := 192) (by rw [h₁]; exact ht.1.2),
      ih hy ht.2,mul_zero,add_zero]

end Form
end Cert

end J2.Eight351
