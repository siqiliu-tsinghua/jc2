module

public import J2.Check.Block

/-! # Coefficient equations that are sums of scalar multiples of bilinear rows -/

@[expose] public section
namespace J2.Check

abbrev Weighted := List (ℕ × Row)

def weightedValue {K : Type*} [Field K] (σ : ℕ → K) : Weighted → K
  | [] => 0
  | (m,r)::rs => value σ m * rowValue σ r + weightedValue σ rs

def weighted (db : Book) (e d : ℕ) : Weighted → Sum
  | [] => []
  | (m,r)::rs =>
    add (mul (expand db e [(m,1,1)]) (expand db d r)) (weighted db e d rs)

variable {K : Type*} [Field K] {σ : ℕ → K} {db : Book} {f : Fact}
  {e d : ℕ} {w : Weighted} {t : ℤ} {p q r : Sum}

theorem Holds.weighted (h : Holds σ db) (e d : ℕ) (w : Weighted) :
    eval σ (Check.weighted db e d w) = (e:K)*d*weightedValue σ w := by
  induction w with
  | nil => simp [Check.weighted,eval,weightedValue]
  | cons x xs ih =>
    obtain ⟨m,r⟩ := x
    rw [Check.weighted,eval_add,eval_mul,h.expand,h.expand,ih,weightedValue]
    simp [rowValue,value_one]
    ring

variable [CharZero K]

theorem Holds.step (h : Holds σ db) (hw : weightedValue σ w = 0)
    (ht : t ≠ 0) (he : add (Check.weighted db e d w) (times (1,t) (form f)) = []) :
    Holds σ (f::db) := by
  apply h.cons
  have hz := congrArg (eval σ) he
  rw [eval_add,h.weighted,hw,eval_times,value_one,mul_one,mul_zero,zero_add,eval] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Int.cast_ne_zero.mpr ht)

theorem Holds.factor_ne {x : ℕ} (h : Holds σ db) (hx : value σ x ≠ 0)
    (hd : d ≠ 0) (he : Check.expand db d [(x,1,1)] = mul p q) : eval σ p ≠ 0 := by
  have hz := h.expand d [(x,1,1)]
  rw [he,eval_mul] at hz
  simp [rowValue,value_one] at hz
  exact left_ne_zero_of_mul (hz.trans_ne (mul_ne_zero (Nat.cast_ne_zero.mpr hd) hx))

theorem Holds.divide (h : Holds σ db) (hw : weightedValue σ w = 0)
    (hp : eval σ p ≠ 0) (ht : t ≠ 0)
    (he : Check.weighted db e d w = times (1,t) (mul p q)) : eval σ q = 0 := by
  have hz := h.weighted e d w
  rw [he,eval_times,eval_mul,hw,mul_zero,value_one,mul_one] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Int.cast_ne_zero.mpr ht))).resolve_left hp

theorem Zeroes.force {ps : List Sum} {m n : ℕ} {c : Cert} (h : Zeroes σ ps)
    (he : checks ps (0,1,[(m^n,1)]) c.1 c.2 = true) : value σ m = 0 := by
  have hh := h.check he
  simp only [form,beq_self_eq_true,ite_true,eval,Int.cast_one,one_mul,add_zero,value_pow] at hh
  exact eq_zero_of_pow_eq_zero hh

theorem Zeroes.line {ps : List Sum} {m : ℕ} {c : Cert} (h : Zeroes σ ps)
    (hm : value σ m = 0)
    (he : checks ([(m,1)]::ps) (0,1,p) c.1 c.2 = true) : eval σ p = 0 := by
  have hz : Zeroes σ ([(m,1)]::ps) := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · simp [eval,hm]
    exact h _ ht
  exact hz.check he

end J2.Check
