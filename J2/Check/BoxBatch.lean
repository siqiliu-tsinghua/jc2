module

public import J2.Check.BoxForm

/-! # Families of checked consequences over a common set of generators -/

@[expose] public section
namespace J2.Check.Box
open Form

variable {K : Type*} [Field K] {p n : ℕ} {s : Size} {e : Env K}

def vertical : ℕ → ℕ → Form
  | 0, _ => 0
  | n+1, i => if i < 64 then .int i
    else .int (i%64:ℕ) + .fourth * vertical n (i/64)

theorem vertical_eval (n i : ℕ) (a b c x y z t : K) :
    Form.eval ⟨a,b,c,t⟩ (vertical n i) = Form.eval ⟨x,y,z,t⟩ (vertical n i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [vertical]
    split
    · rfl
    · rw [Form.eval_add,Form.eval_add,Form.eval_mul,Form.eval_mul,ih]
      rfl

def Zeroes (e : Env K) : List Form → Prop
  | [] => True
  | f::fs => Form.eval e f = 0 ∧ Zeroes e fs

theorem Zeroes.append {xs ys : List Form} (h : Zeroes e xs) (k : Zeroes e ys) :
    Zeroes e (xs++ys) := by
  induction xs with
  | nil => exact k
  | cons a l ih => exact ⟨h.1,ih h.2⟩

def dot : List Form → List Form → Form
  | f::fs, g::gs => f*g + dot fs gs
  | [], _ => 0
  | _::_, [] => 0

theorem Zeroes.dot_zero {fs : List Form} (h : Zeroes e fs) (gs : List Form) :
    Form.eval e (dot fs gs) = 0 := by
  induction fs generalizing gs with
  | nil => rw [dot,Form.eval_ofNat,Nat.cast_zero]
  | cons f fs ih =>
    cases gs with
    | nil => rw [dot,Form.eval_ofNat,Nat.cast_zero]
    | cons g gs =>
      rw [dot,Form.eval_add,Form.eval_mul,h.1,zero_mul,zero_add]
      exact ih h.2 gs

abbrev Rows := List (Form × List Form)

def batch (s : Size) (p n : ℕ) (fs : List Form) (d : Form) (l : Rows) : Bool :=
  l.all fun t => Form.test s p n (t.1*d - dot fs t.2)

theorem Zeroes.infer_batch [CharP K p] {fs : List Form} {d : Form} {l : Rows}
    (h : Zeroes e fs) (hp : 0 < p) (hq : p ≤ 256) (hd : Form.eval e d ≠ 0)
    (ht : batch s p n fs d l = true) : Zeroes e (l.map Prod.fst) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [batch,List.all_cons,Bool.and_eq_true] at ht
    have hv := Form.verified e hp hq ht.1
    rw [Form.eval_sub,Form.eval_mul,h.dot_zero,sub_zero] at hv
    exact ⟨(mul_eq_zero.mp hv).resolve_right hd,ih ht.2⟩

theorem Zeroes.infer_rows [CharP K p] {fs : List Form} {l : Rows} (h : Zeroes e fs)
    (hp : 0 < p) (hq : p ≤ 256) (ht : batch s p n fs 1 l = true) :
    Zeroes e (l.map Prod.fst) :=
  h.infer_batch hp hq (by rw [Form.eval_ofNat,Nat.cast_one]; exact one_ne_zero) ht

end J2.Check.Box
