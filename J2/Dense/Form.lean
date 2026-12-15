module

public import J2.Dense.Cell
public import J2.Check.PackedRow

/-! # An arithmetic expression checker with base-64 coefficient rows -/

@[expose] public section
noncomputable section
namespace J2.Dense
open Polynomial Check.Packed

variable {K : Type*} [Field K] {x y z u v : K} {i j d e a b m n p : ℕ}
    {f g : Polynomial ℕ}

abbrev Code := List (ℕ × ℕ × ℕ)

def word : ℕ → ℕ → Cell
  | 0, u => .lit u
  | k+1,u =>
    if u < 64 then .lit u else .plus (.lit (u%64)) (.prod .fst (word k (u/64)))

noncomputable def value (x : K) : ℕ → ℕ → K
  | 0,u => u
  | k+1,u =>
    if u < 64 then u else ↑(u%64)+x*value x k (u/64)

abbrev val (x : K) (u : ℕ) := value x 255 u

def load : Code → Cell
  | [] => .lit 0
  | (j,k,u)::l => .plus (.prod (.mono (width*(j%height+height*k)) 1) (word 255 u)) (load l)

noncomputable def decode (x y z : K) : Code → K
  | [] => 0
  | (j,k,u)::l => y^(j%height)*z^k*val x u+decode x y z l

theorem word_ok (x y z : K) (n w : ℕ) : Cell.Encodes x y z (word n w) (value x n w) := by
  induction n generalizing w with
  | zero => exact Cell.lit_ok x y z w
  | succ n ih =>
    rw [word,value]
    split
    · exact Cell.lit_ok x y z _
    exact (Cell.lit_ok x y z _).add ((Cell.fst_ok x y z).mul (ih _))

theorem decode_ok (x y z : K) (l : Code) : Cell.Encodes x y z (load l) (decode x y z l) := by
  induction l with
  | nil => simpa only [load,decode,Nat.cast_zero] using Cell.lit_ok x y z 0
  | cons e l ih =>
    obtain ⟨j,k,w⟩ := e
    exact ((Cell.yz_ok x y z (j%height) k (Nat.mod_lt j (by decide))).mul (word_ok x y z 255 w)).add ih

inductive Form
  | int (a : ℤ)
  | var
  | second
  | third
  | input (f : Code)
  | plus (f g : Form)
  | prod (f g : Form)

instance : Add Form := ⟨Form.plus⟩
instance : Mul Form := ⟨Form.prod⟩
instance : Neg Form := ⟨fun f => Form.int (-1)*f⟩
instance : Sub Form := ⟨fun f g => f+ -g⟩
instance (n : ℕ) : OfNat Form n := ⟨Form.int n⟩

namespace Form

def total (f : ℕ → Form) : ℕ → Form
  | 0 => 0
  | n+1 => f n + total f n

def compile (p : ℕ) : Form → Cell
  | .int i => .lit (i%(p:ℤ)).toNat
  | .var => .fst
  | .second => .mono width 1
  | .third => .mono (width*height) 1
  | .input f => load f
  | .plus f g => .plus (compile p f) (compile p g)
  | .prod f g => .prod (compile p f) (compile p g)

def test (p : ℕ) (f : Form) := (compile p f).test p

noncomputable def eval (x y z : K) : Form → K
  | .int i => i
  | .var => x
  | .second => y
  | .third => z
  | .input f => decode x y z f
  | .plus f g => eval x y z f + eval x y z g
  | .prod f g => eval x y z f * eval x y z g

variable (x y z : K)

@[simp] theorem eval_int (i : ℤ) : eval x y z (.int i) = i := rfl
@[simp] theorem eval_var : eval x y z .var = x := rfl
@[simp] theorem eval_second : eval x y z .second = y := rfl
@[simp] theorem eval_third : eval x y z .third = z := rfl
@[simp] theorem eval_input (f : Code) : eval x y z (.input f) = decode x y z f := rfl

@[simp] theorem eval_ofNat (n : ℕ) : eval x y z (OfNat.ofNat n) = (n:K) :=
  Int.cast_natCast _

@[simp] theorem eval_add (f g : Form) :
    eval x y z (f+g) = eval x y z f + eval x y z g := rfl

@[simp] theorem eval_mul (f g : Form) :
    eval x y z (f*g) = eval x y z f * eval x y z g := rfl

@[simp] theorem eval_neg (f : Form) : eval x y z (-f) = -eval x y z f := by
  change ((-1:ℤ):K)*_ = _
  simp

@[simp] theorem eval_sub (f g : Form) :
    eval x y z (f-g) = eval x y z f - eval x y z g := by
  change eval x y z (f+ -g) = _
  rw [eval_add,eval_neg,sub_eq_add_neg]

@[simp] theorem eval_total (f : ℕ → Form) (n : ℕ) :
    eval x y z (total f n) = ∑ i ∈ Finset.range n, eval x y z (f i) := by
  induction n with
  | zero => rw [total,eval_ofNat,Nat.cast_zero,Finset.sum_range_zero]
  | succ n ih => rw [total,eval_add,ih,Finset.sum_range_succ,add_comm]

variable [CharP K p]

theorem sound (hp : 0 < p) (f : Form) :
    Cell.Encodes x y z (compile p f) (eval x y z f) := by
  induction f with
  | int i => rw [eval_int,← char_cast hp]; exact Cell.lit_ok x y z _
  | var => exact Cell.fst_ok x y z
  | second =>
    simpa only [pow_one,pow_zero,mul_one] using! Cell.yz_ok x y z 1 0 (by decide)
  | third =>
    simpa only [pow_one,pow_zero,one_mul] using! Cell.yz_ok x y z 0 1 (by decide)
  | input f => exact decode_ok x y z f
  | plus f g hf hg => exact hf.add hg
  | prod f g hf hg => exact hf.mul hg

theorem verified (hp : 0 < p) (hq : p ≤ 64) {f : Form} (he : test p f = true) :
    eval x y z f = 0 := (sound x y z hp f).zero hq he

end Form

end J2.Dense
