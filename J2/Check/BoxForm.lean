module

public import J2.Check.Box
import J2.Check.PackedRow

/-! # Expressions and compact input rows for four-variable certificates -/

@[expose] public section
namespace J2.Check.Box

structure Env (K : Type*) where
  x : K
  y : K
  z : K
  t : K

variable {K : Type*} [Field K] {p n : ℕ} {s : Size}

namespace Code

def lit (s : Size) (a : ℕ) := atom s 0 0 0 0 a
def first (s : Size) := atom s 1 0 0 0 1

def read (s : Size) : ℕ → ℕ → Code
  | 0, _ => lit s 0
  | n+1, i => if i < 64 then lit s i
    else plus (lit s (i%64)) (prod (first s) (read s n (i/64)))

def rows (s : Size) : Packed.Codes → Code
  | [] => lit s 0
  | (j,i)::l => plus (prod (atom s 0 (j%256) (j/256%256) (j/65536) 1) (read s 128 i)) (rows s l)

noncomputable def digits (x : K) : ℕ → ℕ → K
  | 0, _ => 0
  | n+1, i => if i < 64 then i else (i%64 : ℕ) + x*digits x n (i/64)

noncomputable def val (e : Env K) : Packed.Codes → K
  | [] => 0
  | (j,i)::l => e.y^(j%256)*e.z^(j/256%256)*e.t^(j/65536)*digits e.x 128 i + val e l

variable (e : Env K)

theorem lit_ok (a : ℕ) : Encodes s e.x e.y e.z e.t (lit s a) a := by
  simpa [lit] using atom_ok s e.x e.y e.z e.t 0 0 0 0 a

theorem first_ok : Encodes s e.x e.y e.z e.t (first s) e.x := by
  simpa [first] using atom_ok s e.x e.y e.z e.t 1 0 0 0 1

theorem read_ok (n i : ℕ) : Encodes s e.x e.y e.z e.t (read s n i) (digits e.x n i) := by
  induction n generalizing i with
  | zero => simpa [read,digits] using lit_ok (s := s) e 0
  | succ n ih =>
    rw [read,digits]
    split
    · exact lit_ok e _
    · exact (lit_ok e _).add ((first_ok e).mul (ih _))

theorem rows_ok (l : Packed.Codes) : Encodes s e.x e.y e.z e.t (rows s l) (val e l) := by
  induction l with
  | nil => simpa [rows,val] using lit_ok (s := s) e 0
  | cons a l ih =>
    obtain ⟨j,i⟩ := a
    have h := atom_ok s e.x e.y e.z e.t 0 (j%256) (j/256%256) (j/65536) 1
    simp only [pow_zero,Nat.cast_one,one_mul] at h
    exact (h.mul (read_ok e 128 i)).add ih

end Code

inductive Form
  | int : ℤ → Form
  | fst
  | snd
  | third
  | fourth
  | code : Packed.Codes → Form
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

def compile (s : Size) (p : ℕ) : Form → Code
  | .int z => .lit s (z%(p:ℤ)).toNat
  | .fst => .first s
  | .snd => .atom s 0 1 0 0 1
  | .third => .atom s 0 0 1 0 1
  | .fourth => .atom s 0 0 0 1 1
  | .code l => .rows s l
  | .plus f g => .plus (compile s p f) (compile s p g)
  | .prod f g => .prod (compile s p f) (compile s p g)

def test (s : Size) (p n : ℕ) (f : Form) := Code.test s p n (compile s p f)

noncomputable def eval (e : Env K) : Form → K
  | .int z => z
  | .fst => e.x
  | .snd => e.y
  | .third => e.z
  | .fourth => e.t
  | .code l => Code.val e l
  | .plus f g => eval e f + eval e g
  | .prod f g => eval e f * eval e g

variable (e : Env K)

@[simp] theorem eval_int (z : ℤ) : eval e (.int z) = (z:K) := rfl
@[simp] theorem eval_ofNat (n : ℕ) : eval e (OfNat.ofNat n) = (n:K) := by
  change ((n:ℤ):K) = _
  rw [Int.cast_natCast]
@[simp] theorem eval_fst : eval e .fst = e.x := rfl
@[simp] theorem eval_snd : eval e .snd = e.y := rfl
@[simp] theorem eval_third : eval e .third = e.z := rfl
@[simp] theorem eval_fourth : eval e .fourth = e.t := rfl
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
    Code.Encodes s e.x e.y e.z e.t (compile s p f) (eval e f) := by
  induction f with
  | int z =>
    rw [eval_int,← Packed.char_cast hp]
    exact Code.lit_ok e _
  | fst => exact Code.first_ok e
  | snd => simpa [compile] using Code.atom_ok s e.x e.y e.z e.t 0 1 0 0 1
  | third => simpa [compile] using Code.atom_ok s e.x e.y e.z e.t 0 0 1 0 1
  | fourth => simpa [compile] using Code.atom_ok s e.x e.y e.z e.t 0 0 0 1 1
  | code l => exact Code.rows_ok e _
  | plus f g hf hg => exact hf.add hg
  | prod f g hf hg => exact hf.mul hg

theorem verified (hp : 0 < p) (hq : p ≤ 256) {f : Form} (he : test s p n f = true) :
    eval e f = 0 := (sound e hp f).zero hq he

end Form

end J2.Check.Box
