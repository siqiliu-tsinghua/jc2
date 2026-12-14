module

public import J2.IntegralAxis.Test.Recovery

/-! # Polynomial slots for the cube and its unrestricted high coefficients -/

@[expose] public section
noncomputable section
namespace J2.IntegralAxis.Test
open Polynomial Check.Lanes

variable {K : Type*} [Field K] {p k i n j : ℕ} {s u a b c : K}
    {f g φ ψ : Polynomial K} {e : Form.Env K} {Q : ℕ → Form}
variable {R : Rule} {D : Table}

def conv (P Q : ℕ → Form) (n : ℕ) :=
  Form.total (fun i => P i*Q (n-i)) (n+1)

theorem Known.conv {P : ℕ → Form} (h : Known e n P f) (h' : Known e n Q g) :
    Known e n (conv P Q) (f*g) := by
  intro j hj
  rw [Test.conv,Form.eval_total,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i l => f.coeff i*g.coeff l)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [Form.eval_mul,h i (by omega),h' (j-i) (by omega)]

def cube (P : ℕ → Form) := conv (conv P P) P

theorem Known.cube (h : Known e n Q φ) : Known e n (cube Q) (φ^3) := by
  rw [pow_succ,pow_two]
  exact (h.conv h).conv h

def cut (k : ℕ) (P : ℕ → Form) (i : ℕ) := if i ≤ k then P i else .code []

theorem eval_empty (e : Form.Env K) : (Form.code []).eval e = 0 := by
  have h := Classical.choose_spec (Check.Lanes.load_ok e.assign e.x e.y [])
  change Means e.assign e.x e.y [] ((Form.code []).eval e) at h
  generalize Form.eval e (.code []) = z at h ⊢
  cases h; rfl

theorem Known.cut (h : Known e n Q φ) (hk : k < n) (m : ℕ) :
    Known e m (cut k Q) (initial k φ) := by
  intro i _
  rw [Test.cut]
  split
  · rename_i hi
    rw [h _ (by omega)]
    exact (initial_agree φ k).coeff (by omega)
  rw [eval_empty,coeff_eq_zero_of_natDegree_lt ((initial_degree φ k).trans_lt (by omega))]

def left (R : Rule) (D : Table) (i : ℕ) : Form :=
  if i ≤ 3*R.k then .code (D.left i) else .code []

def high (R : Rule) (D : Table) (i : ℕ) : Form :=
  if R.a = 0 then .input i
  else cube (cut R.k D.coef) i + D.coef (R.k+1)*Form.input i

def checkLeft (p : ℕ) (R : Rule) (D : Table) :=
  batch p (3*R.k+1) fun i =>
    left R D i - (if i ≤ R.depth then cube D.coef i else high R D i)

def slots (R : Rule) (f φ : Polynomial K) (i : ℕ) : K :=
  if i ≤ R.depth then φ.coeff i
  else if R.a = 0 then f.coeff i
  else (f.coeff i-((initial R.k φ)^3).coeff i)/φ.coeff (R.k+1)

structure Assigned (R : Rule) (e : Form.Env K) (c : K) (f g φ : Polynomial K) : Prop
    extends Instance R e c f g φ where
  slots_eq : e.z = slots R f φ
  regular : R.a ≠ 0 → φ.coeff (R.k+1) ≠ 0

variable [CharP K p]

omit [CharP K p] in
theorem Assigned.high (h : Assigned R e c f g φ) (v : Valid R p)
    (hd : Known e (R.depth+1) D.coef φ) (hi : R.depth < i) (hi' : i ≤ 3*R.k) :
    (high R D i).eval e = f.coeff i := by
  have hb := R.bounds
  have hj := hi'.trans_lt v.size.2
  have hk := v.big
  unfold Test.high
  split
  · rename_i ha
    rw [Form.eval_input e hj,h.slots_eq]
    simp [slots,ha,hi.not_ge]
  rename_i ha
  rw [Form.eval_add,Form.eval_mul,Form.eval_input e hj,h.slots_eq,
    (hd.cut (by omega : R.k < R.depth+1) (i+1)).cube _ (by omega),hd _ (by omega)]
  simp only [slots,hi.not_ge,ha,↓reduceIte,mul_div_cancel₀ _ (h.regular ha)]
  ring

theorem Assigned.left (h : Assigned R e c f g φ) (v : Valid R p)
    (hd : checkRoot p R D = true) (ht : checkLeft p R D = true) (i : ℕ) :
    (left R D i).eval e = f.coeff i := by
  by_cases hi : i ≤ 3*R.k
  · have hl := batch_ok e v ht (by omega : i < 3*R.k+1)
    have hh := h.toInstance.root v hd
    rw [Form.eval_sub,sub_eq_zero] at hl
    rw [hl]
    split
    · rename_i hi'
      rw [hh.cube i (by omega)]
      exact (h.model.cube.coeff (by have := v.big; omega : i < 7*R.k-1)).symm
    exact h.high v hh (by omega) hi
  rw [coeff_eq_zero_of_natDegree_lt (h.model.df.trans_lt (by omega))]
  simp only [Test.left,hi,↓reduceIte,eval_empty]

end J2.IntegralAxis.Test
