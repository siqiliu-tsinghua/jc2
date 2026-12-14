module

public import J2.Check.Lanes.Sparse
public import J2.Check.Labels
public import J2.Check.PackedRow

/-! # Checked arithmetic expressions in a finite characteristic -/

@[expose] public section
namespace J2.Check.Lanes

/-- The first two indeterminates are packed together. The other indeterminates
use the same prime labels as the sparse checker. -/
inductive Form
  | int : ℤ → Form
  | fst
  | snd
  | input : ℕ → Form
  | code : Codes → Form
  | plus : Form → Form → Form
  | prod : Form → Form → Form

instance : Add Form := ⟨Form.plus⟩
instance : Mul Form := ⟨Form.prod⟩
instance : Neg Form := ⟨fun f => Form.int (-1)*f⟩
instance : Sub Form := ⟨fun f g => f+ -g⟩
instance (n : ℕ) : OfNat Form n := ⟨Form.int n⟩

namespace Form

def power (f : Form) : ℕ → Form
  | 0 => 1
  | n+1 => f*power f n

def total (f : ℕ → Form) : ℕ → Form
  | 0 => 0
  | n+1 => f n + total f n

def compile (p : ℕ) : Form → Expr
  | .int z => [(1,.lit (z%(p:ℤ)).toNat)]
  | .fst => [(1,.fst)]
  | .snd => [(1,.snd)]
  | .input i => [(label i,.lit 1)]
  | .code l => load l
  | .plus f g => merge (compile p f) (compile p g)
  | .prod f g => mul (compile p f) (compile p g)

def test (p : ℕ) (f : Form) := vanish p (compile p f)

variable {K : Type*} [Field K] {p : ℕ}

structure Env (K : Type*) where
  x : K
  y : K
  z : ℕ → K

noncomputable def Env.assign (e : Env K) := fun i => e.z (decode i)

noncomputable def eval (e : Env K) : Form → K
  | .int z => z
  | .fst => e.x
  | .snd => e.y
  | .input i => value e.assign (label i)
  | .code l => Classical.choose (load_ok e.assign e.x e.y l)
  | .plus f g => eval e f + eval e g
  | .prod f g => eval e f * eval e g

variable (e : Env K)

@[simp] theorem eval_int (z : ℤ) : eval e (.int z) = (z:K) := rfl
@[simp] theorem eval_ofNat (n : ℕ) : eval e (OfNat.ofNat n) = (n:K) := by
  change ((n:ℤ):K) = _
  rw [Int.cast_natCast]
@[simp] theorem eval_fst : eval e .fst = e.x := rfl
@[simp] theorem eval_snd : eval e .snd = e.y := rfl
theorem eval_input {i : ℕ} (h : i < 512) : eval e (.input i) = e.z i := value_label e.z h
@[simp] theorem eval_add (f g : Form) : eval e (f+g) = eval e f+eval e g := rfl
@[simp] theorem eval_mul (f g : Form) : eval e (f*g) = eval e f*eval e g := rfl
@[simp] theorem eval_neg (f : Form) : eval e (-f) = -eval e f := by
  change ((-1:ℤ):K)*eval e f = _
  simp
@[simp] theorem eval_sub (f g : Form) : eval e (f-g) = eval e f-eval e g := by
  change eval e (f+ -g) = _
  rw [eval_add,eval_neg,sub_eq_add_neg]

@[simp] theorem eval_power (f : Form) (n : ℕ) : eval e (power f n) = eval e f^n := by
  induction n with
  | zero => rw [power,eval_ofNat,Nat.cast_one,pow_zero]
  | succ n ih => rw [power,eval_mul,ih,pow_succ']

@[simp] theorem eval_total (f : ℕ → Form) (n : ℕ) :
    eval e (total f n) = ∑ i ∈ Finset.range n, eval e (f i) := by
  induction n with
  | zero => rw [total,eval_ofNat,Nat.cast_zero,Finset.sum_range_zero]
  | succ n ih => rw [total,eval_add,ih,Finset.sum_range_succ,add_comm]

variable [CharP K p]

theorem sound (hp : 0 < p) (f : Form) :
    Means e.assign e.x e.y (compile p f) (eval e f) := by
  induction f with
  | int z =>
    rw [eval_int,← Packed.char_cast hp]
    exact Means.atom (Cell.lit_ok e.x e.y _)
  | fst => exact Means.atom (Cell.fst_ok e.x e.y)
  | snd => exact Means.atom (Cell.snd_ok e.x e.y)
  | input i =>
    have h := Means.single (σ := e.assign) (Cell.lit_ok e.x e.y 1) (label i)
    rw [Nat.cast_one,mul_one] at h
    exact h
  | code l => exact Classical.choose_spec (load_ok e.assign e.x e.y l)
  | plus f g hf hg => exact hf.add hg
  | prod f g hf hg => exact hf.prod hg

theorem verified (hp : 0 < p) (hq : p ≤ 64) {f : Form} (he : f.test p = true) :
    eval e f = 0 := (sound e hp f).zero hq he

end Form

end J2.Check.Lanes
