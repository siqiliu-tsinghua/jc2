module

public import J2.Check.Exact

/-! # Signed sparse rows for exact integer certificates -/

@[expose] public section
namespace J2.Check.Exact

abbrev Row := List (ℕ × ℤ)

inductive Form
  | int : ℤ → Form
  | fst
  | snd
  | third
  | data : Row → Form
  | plus : Form → Form → Form
  | neg : Form → Form
  | prod : Form → Form → Form

instance : Add Form := ⟨Form.plus⟩
instance : Mul Form := ⟨Form.prod⟩
instance : Neg Form := ⟨Form.neg⟩
instance : Sub Form := ⟨fun f g => f+ -g⟩
instance (n : ℕ) : OfNat Form n := ⟨Form.int n⟩

namespace Form

def power (a : Form) : ℕ → Form
  | 0 => 1
  | n+1 => a*power a n

def coeff (i : ℕ) : ℤ → Code
  | .ofNat a => .atom i a
  | .negSucc a => .neg (.atom i (a+1))

def row : Row → Code
  | [] => .atom 0 0
  | (i,a)::l => .plus (coeff i a) (row l)

def compile : Form → Code
  | .int a => coeff 0 a
  | .fst => .atom 1 1
  | .snd => .atom width 1
  | .third => .atom (width*width) 1
  | .data l => row l
  | .plus a b => .plus (compile a) (compile b)
  | .prod a b => .prod (compile a) (compile b)
  | .neg a => .neg (compile a)

def test (a : Form) := a.compile.test

variable {K : Type*} [Field K] (x y z : K)

noncomputable def read : Row → K
  | [] => 0
  | (i,a)::l => a*atIndex x y z i+read l

noncomputable def eval : Form → K
  | .int a => a
  | .fst => x
  | .snd => y
  | .third => z
  | .data l => read x y z l
  | .plus a b => eval a + eval b
  | .prod a b => eval a * eval b
  | .neg a => -eval a

@[simp] theorem eval_int (a : ℤ) : eval x y z (.int a) = (a:K) := rfl
@[simp] theorem eval_ofNat (n : ℕ) :
    eval x y z (OfNat.ofNat n) = (n:K) := by change ((↑n:ℤ):K) = _;simp
@[simp] theorem eval_fst : eval x y z .fst = x := rfl
@[simp] theorem eval_snd : eval x y z .snd = y := rfl
@[simp] theorem eval_third : eval x y z .third = z := rfl
@[simp] theorem eval_data (l : Row) : eval x y z (.data l) = read x y z l := rfl
@[simp] theorem eval_plus (a b : Form) : eval x y z (a+b) = eval x y z a + eval x y z b := rfl
@[simp] theorem eval_prod (a b : Form) : eval x y z (a*b) = eval x y z a * eval x y z b := rfl
@[simp] theorem eval_neg (a : Form) : eval x y z (-a) = -eval x y z a := rfl
@[simp] theorem eval_sub (a b : Form) : eval x y z (a-b) = eval x y z a - eval x y z b := by
  rw [sub_eq_add_neg]; rfl
@[simp] theorem eval_power (a : Form) (n : ℕ) :
    eval x y z (a.power n) = eval x y z a ^ n := by
  induction n with
  | zero => rw [power,eval_ofNat,Nat.cast_one,pow_zero]
  | succ n ih => rw [power,eval_prod,ih,pow_succ']

theorem coeff_ok (i : ℕ) (a : ℤ) :
    Code.Encodes x y z (coeff i a) (a*atIndex x y z i) := by
  cases a with
  | ofNat a => simpa [coeff] using Code.atom_ok x y z i a
  | negSucc a =>
    convert (Code.atom_ok x y z i (a+1)).negate using 1
    · rfl
    simp [Int.negSucc_eq]
    ring

theorem row_ok (l : Row) : Code.Encodes x y z (row l) (read x y z l) := by
  induction l with
  | nil => simpa [row,read] using Code.atom_ok x y z 0 0
  | cons a l ih =>
    obtain ⟨i,a⟩ := a
    exact (coeff_ok x y z i a).add ih

theorem compile_ok (a : Form) : Code.Encodes x y z a.compile (eval x y z a) := by
  induction a with
  | int a => simpa [compile,atIndex] using coeff_ok x y z 0 a
  | fst => simpa [compile,atIndex,width] using Code.atom_ok x y z 1 1
  | snd => simpa [compile,atIndex,width] using Code.atom_ok x y z width 1
  | third => simpa [compile,atIndex,width] using Code.atom_ok x y z (width*width) 1
  | data l => exact row_ok x y z l
  | plus _ _ h k => exact h.add k
  | prod _ _ h k => exact h.mul k
  | neg _ h => exact h.negate

theorem sound {a : Form} (h : a.test = true) : eval x y z a = 0 :=
  (compile_ok x y z a).zero h

end Form
end J2.Check.Exact
