module

public import J2.IntegralAxis.Test.Action

/-! # Triangular recovery of the affine constant and coefficient slots -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis.Test
open Polynomial Check.Lanes

structure Rule where
  k : ℕ
  s : ℕ
  a : ℕ
  b : ℤ

structure Table where
  constant : Codes
  root : ℕ → Codes
  left : ℕ → Codes
  right : ℕ → Codes
  gaps : ℕ → Codes

def Rule.depth (R : Rule) := 2*R.k + if R.a = 0 then 0 else 1
def Rule.slope (R : Rule) : Form := if R.a = 0 then .int R.b else .fst

def Rule.diagonal (R : Rule) (i : ℕ) : ℤ :=
  i*(R.b-((R.k:ℤ)-i)*(2*R.k-i)*(R.s:ℤ)^3)

def Table.coef (D : Table) (i : ℕ) : Form :=
  if i = 0 then 1 else if i = 1 then 0 else .code (D.root i)

def row (R : Rule) (D : Table) (n : ℕ) :=
  residual R.k (num R.s) .snd (num R.a) R.slope (.code D.constant) D.coef n

def solve (p : ℕ) (R : Rule) (D : Table) (i : ℕ) : Form :=
  if R.a = 0 then
    if R.diagonal i % (p:ℤ) = 0 then D.coef i - .input i else row R D (i-1)
  else if i = 2 then D.coef i - .input i else row R D (i-2)

def batch (p n : ℕ) (f : ℕ → Form) :=
  (List.range n).all fun i => (f i).test p

def checkRoot (p : ℕ) (R : Rule) (D : Table) :=
  (row R D 0).test p && batch p (R.depth-1) (fun n => solve p R D (n+2))

structure Valid (R : Rule) (p : ℕ) : Prop where
  big : 3 ≤ R.k
  char : 12*R.k < p
  prime : p ≤ 64
  small : R.a < p

variable {K : Type*} [Field K] {p k i n j : ℕ} {s u a b c : K}
    {f g φ ψ : Polynomial K} {e : Form.Env K} {Q : ℕ → Form}
variable {R : Rule} {D : Table}

theorem Rule.bounds (R : Rule) : 2*R.k ≤ R.depth ∧ R.depth ≤ 2*R.k+1 := by
  unfold Rule.depth; split <;> omega

theorem Valid.pos (v : Valid R p) : 0 < p := by have := v.char; omega

theorem Valid.size (v : Valid R p) : R.depth < 512 ∧ 3*R.k < 512 := by
  have := v.char
  have := v.prime
  have := R.bounds
  omega

variable [CharP K p]

theorem batch_ok (e : Form.Env K) (v : Valid R p)
    (h : batch p n Q = true) (hi : i < n) : (Q i).eval e = 0 :=
  Form.verified e v.pos v.prime (List.all_eq_true.mp h i (List.mem_range.mpr hi))

theorem Valid.diagonal (_v : Valid R p) (e : Form.Env K) (ha : R.a = 0)
    (hn : ¬ R.diagonal i % (p:ℤ) = 0) :
    (i:K)*(R.slope.eval e-((R.k:K)-i)*(2*R.k-i)*((num R.s).eval e)^3) ≠ 0 := by
  have hh : ((R.diagonal i:ℤ):K) ≠ 0 := by
    rw [Ne,CharP.intCast_eq_zero_iff K p]
    exact fun ht => hn (Int.emod_eq_zero_of_dvd ht)
  simp only [Rule.diagonal,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat] at hh
  simpa [Rule.slope,ha] using hh

structure Instance (R : Rule) (e : Form.Env K) (c : K) (f g φ : Polynomial K) : Prop where
  model : Reduced R.k ((num R.s).eval e) (Form.snd.eval e) ((num R.a).eval e)
    (R.slope.eval e) c f g φ
  input : ∀ i, i ≤ R.depth → e.z i = φ.coeff i

theorem Instance.start (h : Instance R e c f g φ) (D : Table) : Known e 2 D.coef φ := by
  intro i hi
  interval_cases i
  · simp [Table.coef,h.model.base,Form.eval_ofNat e 1]
  simp [Table.coef,h.model.center,Form.eval_ofNat e 0]

omit [CharP K p] in
theorem Instance.free (h : Instance R e c f g φ) (v : Valid R p) (hi : i ≤ R.depth)
    (he : (D.coef i - Form.input i).eval e = 0) : (D.coef i).eval e = φ.coeff i := by
  rw [Form.eval_sub,Form.eval_input e (hi.trans_lt v.size.1),h.input i hi,sub_eq_zero] at he
  exact he

theorem Instance.solved (_h : Instance R e c f g φ) (v : Valid R p) (hd : checkRoot p R D = true)
    (hi : 2 ≤ i) (hi' : i ≤ R.depth) : (solve p R D i).eval e = 0 := by
  rw [checkRoot,Bool.and_eq_true] at hd
  have he := batch_ok e v hd.2 (by omega : i-2 < R.depth-1)
  rw [Nat.sub_add_cancel hi] at he
  exact he

theorem Instance.coefficient (h : Instance R e c f g φ) (v : Valid R p) (hd : checkRoot p R D = true) :
    (Form.code D.constant).eval e = c := by
  have hk := v.big
  have hh := difference (C := .code D.constant) h.model ((h.start D).less (by decide : 0+1 ≤ 2))
    (by omega : 0 < 2*R.k)
  have ht : (num R.a).eval e*((D.coef 2).eval e-φ.coeff 2) = 0 := by
    by_cases ha : R.a = 0
    · rw [eval_num,ha,Nat.cast_zero,zero_mul]
    have he := h.solved v hd (by decide : 2 ≤ 2) (by have := R.bounds; omega)
    simp only [solve,ha,↓reduceIte] at he
    rw [h.free v (by have := R.bounds; omega) he,sub_self,mul_zero]
  rw [checkRoot,Bool.and_eq_true] at hd
  have hl := Form.verified e v.pos v.prime hd.1
  unfold row at hl
  rw [hl,h.start D 1 (by decide),h.model.base] at hh
  have hn := Good.natCast_nonzero (K := K) (p := p) (by omega : 0 < R.k) (by have := v.char; omega)
  apply mul_left_cancel₀ hn
  push_cast at hh
  linear_combination hh+2*ht

end J2.IntegralAxis.Test
