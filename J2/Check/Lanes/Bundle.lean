module

public import J2.Check.Lanes.Form
public import J2.Check.Lanes.Tagged

/-! # Checking arithmetic expressions in grouped coefficient tables -/

@[expose] public section
noncomputable section
namespace J2.Check.Lanes

/-- An expression may use previously computed, byte-packed coefficient tables.
The tables have no algebraic meaning until checked by an identity. -/
inductive Bundle
  | form : Form → Bundle
  | row : Tagged.Groups → Bundle
  | plus : Bundle → Bundle → Bundle
  | prod : Bundle → Bundle → Bundle

namespace Bundle

instance : Add Bundle := ⟨.plus⟩
instance : Mul Bundle := ⟨.prod⟩
instance : Neg Bundle := ⟨fun a => form (.int (-1))*a⟩
instance : Sub Bundle := ⟨fun a b => a + -b⟩
instance (n : ℕ) : OfNat Bundle n := ⟨form (OfNat.ofNat n)⟩

def total (f : ℕ → Bundle) : ℕ → Bundle
  | 0 => 0
  | n+1 => f n + total f n

def compile (p : ℕ) : Bundle → Expr
  | .form f => f.compile p
  | .row g => Tagged.combine (Tagged.unpack g)
  | .plus a b => merge (compile p a) (compile p b)
  | .prod a b => mul (compile p a) (compile p b)

def test (p : ℕ) (f : Bundle) := vanish p (compile p f)

variable {K : Type*} [Field K] {p : ℕ} (e : Form.Env K)

def eval : Bundle → K
  | .form f => Form.eval e f
  | .row g => Classical.choose (Tagged.load e.assign e.x e.y g)
  | .plus a b => eval a + eval b
  | .prod a b => eval a * eval b

@[simp] theorem eval_form (f : Form) : eval e (.form f) = Form.eval e f := rfl
@[simp] theorem eval_ofNat (n : ℕ) : eval e (OfNat.ofNat n) = (n:K) := Form.eval_ofNat e n
@[simp] theorem eval_add (a b : Bundle) : eval e (a+b) = eval e a + eval e b := rfl
@[simp] theorem eval_mul (a b : Bundle) : eval e (a*b) = eval e a * eval e b := rfl
@[simp] theorem eval_neg (a : Bundle) : eval e (-a) = -eval e a := by
  change ((-1:ℤ):K)*eval e a = _
  simp
@[simp] theorem eval_sub (a b : Bundle) : eval e (a-b) = eval e a - eval e b := by
  change eval e (a + -b) = _
  rw [eval_add,eval_neg,sub_eq_add_neg]

@[simp] theorem eval_total (f : ℕ → Bundle) (n : ℕ) :
    eval e (total f n) = ∑ i ∈ Finset.range n, eval e (f i) := by
  induction n with
  | zero => rw [total,eval_ofNat,Nat.cast_zero,Finset.sum_range_zero]
  | succ n ih => rw [total,eval_add,ih,Finset.sum_range_succ,add_comm]

theorem row_ok (g : Tagged.Groups) :
    Tagged.Total e.assign e.x e.y (Tagged.unpack g) (eval e (.row g)) :=
  Classical.choose_spec (Tagged.load e.assign e.x e.y g)

theorem multiple {e : Form.Env K} {g : Tagged.Groups} (h : eval e (.row g) = 0)
    (m : Tagged.Groups) :
    Tagged.Total e.assign e.x e.y (Tagged.product (Tagged.unpack g) (Tagged.unpack m)) 0 := by
  simpa only [h,zero_mul] using (row_ok e g).mul (row_ok e m)

variable [CharP K p]

theorem sound (hp : 0 < p) (f : Bundle) :
    Means e.assign e.x e.y (compile p f) (eval e f) := by
  induction f with
  | form a => exact Form.sound e hp a
  | row g => exact (row_ok e g).combine
  | plus _ _ ha hb => exact ha.add hb
  | prod _ _ ha hb => exact ha.prod hb

theorem verified (hp : 0 < p) (hq : p ≤ 256) {f : Bundle} (he : test p f = true) :
    eval e f = 0 := (sound e hp f).zero_byte hq he

theorem entry_zero {e : Form.Env K} {s : Tagged.Blocks} {n i k w : ℕ}
    (h : Tagged.Total e.assign e.x e.y s 0) (hp : p ≤ 256)
    (hc : Tagged.Covered p ((w,[(label i ^ k,.lit 1)])::s) n)
    (he : Tagged.bounded n ((w,[(label i ^ k,.lit 1)])::s) = true)
    (hi : i < 512) : e.z i = 0 := by
  have ht := Means.single (σ := e.assign) (Cell.lit_ok e.x e.y 1) (label i ^ k)
  have hv := (Tagged.Total.cons ht h).zero hp hc he
  rw [value_pow,show value e.assign (label i) = e.z i from value_label e.z hi,
    Nat.cast_one,mul_one,add_zero] at hv
  exact eq_zero_of_pow_eq_zero hv

end Bundle

end J2.Check.Lanes
