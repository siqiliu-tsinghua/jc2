module

public import J2.Dense.Sparse

/-! # Arithmetic expressions over a root of the verified univariate relation -/

@[expose] public section
noncomputable section
namespace J2.Dense

inductive Term
  | int : ℤ → Term
  | lit : ℕ → Term
  | input : ℕ → Term
  | plus : Term → Term → Term
  | prod : Term → Term → Term

instance : Add Term := ⟨Term.plus⟩
instance : Mul Term := ⟨Term.prod⟩
instance : Neg Term := ⟨fun f => Term.int (-1)*f⟩
instance : Sub Term := ⟨fun f g => f+ -g⟩
instance (n : ℕ) : OfNat Term n := ⟨Term.int n⟩

namespace Term

def power (f : Term) : ℕ → Term
  | 0 => 1
  | n+1 => f*power f n

def total (f : ℕ → Term) : ℕ → Term
  | 0 => 0
  | n+1 => f n + total f n

def compile (r : Rules) : Term → Sparse.Expr
  | .int z => if z = 0 then [] else [(1,(z%(r.prime:ℤ)).toNat)]
  | .lit u => if u = 0 then [] else [(1,encode u)]
  | .input i => [(Check.label i,1)]
  | .plus f g => Sparse.merge r (compile r f) (compile r g)
  | .prod f g => Sparse.mul r (compile r f) (compile r g)

def test (r : Rules) (f : Term) := Sparse.vanish (compile r f)

variable {K : Type*} [Field K] {r : Rules}

structure Env (K : Type*) where
  x : K
  z : ℕ → K

noncomputable def Env.assign (e : Env K) := fun i => e.z (Check.decode i)

noncomputable def eval (e : Env K) : Term → K
  | .int z => z
  | .lit u => val e.x u
  | .input i => Check.value e.assign (Check.label i)
  | .plus f g => eval e f + eval e g
  | .prod f g => eval e f * eval e g

variable (e : Env K)

@[simp] theorem eval_int (z : ℤ) : eval e (.int z) = (z:K) := rfl
@[simp] theorem eval_ofNat (n : ℕ) : eval e (OfNat.ofNat n) = (n:K) := by
  change ((n:ℤ):K) = _
  rw [Int.cast_natCast]
@[simp] theorem eval_lit (u : ℕ) : eval e (.lit u) = val e.x u := rfl
theorem eval_input {i : ℕ} (h : i < 512) : eval e (.input i) = e.z i := Check.value_label e.z h
@[simp] theorem eval_add (f g : Term) : eval e (f+g) = eval e f+eval e g := rfl
@[simp] theorem eval_mul (f g : Term) : eval e (f*g) = eval e f*eval e g := rfl
@[simp] theorem eval_neg (f : Term) : eval e (-f) = -eval e f := by
  change ((-1:ℤ):K)*eval e f = _
  simp
@[simp] theorem eval_sub (f g : Term) : eval e (f-g) = eval e f-eval e g := by
  change eval e (f+ -g) = _
  rw [eval_add,eval_neg,sub_eq_add_neg]

@[simp] theorem eval_power (f : Term) (n : ℕ) : eval e (power f n) = eval e f^n := by
  induction n with
  | zero => rw [power,eval_ofNat,Nat.cast_one,pow_zero]
  | succ n ih => rw [power,eval_mul,ih,pow_succ']

@[simp] theorem eval_total (f : ℕ → Term) (n : ℕ) :
    eval e (total f n) = ∑ i ∈ Finset.range n, eval e (f i) := by
  induction n with
  | zero => rw [total,eval_ofNat,Nat.cast_zero,Finset.sum_range_zero]
  | succ n ih => rw [total,eval_add,ih,Finset.sum_range_succ,add_comm]

theorem eval_param : eval e (.lit 64) = e.x := by
  simp [val,value]

variable [CharP K r.prime]

theorem sound (hr : r.Valid e.x) (f : Term) :
    Sparse.Rep e.assign e.x (compile r f) (eval e f) := by
  induction f with
  | int z =>
    rw [compile]
    split
    next hz =>
      subst z
      rw [eval_int,Int.cast_zero]
      exact Sparse.Rep.nil
    have hp := hr.low
    have hq := hr.high
    have h : (z%(r.prime:ℤ)).toNat ≤ budget := by
      have ht := Int.emod_lt_of_pos z (show 0 < (r.prime:ℤ) by omega)
      unfold budget capacity
      omega
    rw [eval_int,← Check.Packed.char_cast (p := r.prime) (by omega)]
    exact Sparse.Rep.atom (small_ok e.x h)
  | lit u =>
    rw [compile]
    split
    next hu =>
      subst u
      rw [eval_lit,show val e.x 0 = 0 by simp [val,value]]
      exact Sparse.Rep.nil
    exact Sparse.Rep.atom (encode_ok e.x u)
  | input i =>
    have h := Sparse.Rep.single (σ := e.assign) (one_ok e.x) (Check.label i)
    rw [mul_one] at h
    exact h
  | plus f g hf hg => exact hf.add hr hg
  | prod f g hf hg => exact hf.prod hr hg

theorem verified (hr : r.Valid e.x) {f : Term} (he : f.test r = true) :
    eval e f = 0 := (sound e hr f).zero he

end Term

end J2.Dense
