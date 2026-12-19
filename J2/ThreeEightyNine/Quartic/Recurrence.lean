module

public import J2.Check.BoxBatch

/-! # Four-term recurrence for the reversed auxiliary polynomial -/

@[expose] public section
namespace J2.ThreeEightyNine.Quartic
open Check.Box

variable {K : Type*} [Field K] [CharP K 61] {e : Env K}

/-- Four initial slots before the auxiliary coefficients keep all subscripts natural. -/
structure Row (e : Env K) (l : K) (w : ℕ → K) : Prop where
  base : w 4 = 1
  before : ∀ n < 4, w n = 0
  after : ∀ n > 21, w n = 0
  step : ∀ n : ℕ, 0 < n → n ≤ 20 →
    3*(n:K)*w (n+4) = (16-3*n)*l*w (n+3) + (32-3*n)*e.x*w (n+2) +
      (48-3*n)*e.y*w (n+1) + (64-3*n)*e.z*w n

def relation (l : Form) (n : ℕ) (a b c d w : Form) : Form :=
  .int (3*n) * w - (.int (16-3*(n:ℤ))*l*a + .int (32-3*(n:ℤ))*.fst*b +
    .int (48-3*(n:ℤ))*.snd*c + .int (64-3*(n:ℤ))*.third*d)

def check (l : Form) : ℕ → Form → Form → Form → Form → List Form → Bool
  | _, _, _, _, _, [] => true
  | n, a, b, c, d, f::fs =>
    Form.test (12,8,7) 61 672 (relation l (n+1) a b c d f) &&
    check l (n+1) f a b c fs

variable {w : ℕ → K} {l a b c d : Form} {n : ℕ}

private theorem agree (r : Row e (Form.eval e l) w)
    (hn : n ≤ 20) (hp : 0 < n)
    (ha : Form.eval e a = w (n+3)) (hb : Form.eval e b = w (n+2))
    (hc : Form.eval e c = w (n+1)) (hd : Form.eval e d = w n) {f : Form}
    (h : Form.test (12,8,7) 61 672 (relation l n a b c d f) = true) :
    Form.eval e f = w (n+4) := by
  have t := Form.verified e (by decide : 0 < 61) (by decide) h
  simp only [relation,Form.eval_sub,Form.eval_add,Form.eval_mul,Form.eval_int,
    Form.eval_fst,Form.eval_snd,Form.eval_third,Int.cast_natCast,Int.cast_mul,Int.cast_sub,
    Int.cast_ofNat,ha,hb,hc,hd,sub_eq_zero] at t
  have hne : ((3*n : ℕ) : K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K 61]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hne
  exact mul_left_cancel₀ hne (t.trans (r.step n hp hn).symm)

private theorem last (r : Row e (Form.eval e l) w) {fs : List Form}
    (h : check l n a b c d fs = true) (hn : n + fs.length ≤ 20)
    (ha : Form.eval e a = w (n+4)) (hb : Form.eval e b = w (n+3))
    (hc : Form.eval e c = w (n+2)) (hd : Form.eval e d = w (n+1)) :
    Zeroes e (fs.drop (17-n)) := by
  induction fs generalizing n a b c d with
  | nil => simp [Zeroes]
  | cons f fs ih =>
    rw [check,Bool.and_eq_true] at h
    rw [List.length_cons] at hn
    have hf := agree r (n:=n+1) (by omega) (by omega) ha hb hc hd h.1
    have next := ih h.2 (by omega) hf ha hb hc
    by_cases nt : n < 17
    · rw [show 17-n = 17-(n+1)+1 by omega,List.drop_succ_cons]
      exact next
    rw [show 17-n = 0 by omega,List.drop_zero]
    rw [show 17-(n+1) = 0 by omega,List.drop_zero] at next
    exact ⟨hf.trans (r.after _ (by omega)),next⟩

theorem Row.final (r : Row e (Form.eval e l) w) {fs : List Form}
    (h : check l 0 1 0 0 0 fs = true) (hn : fs.length ≤ 20) :
    Zeroes e (fs.drop 17) := by
  refine last r h (by omega) ?_ ?_ ?_ ?_
  · simp [Form.eval_ofNat e 1,r.base]
  all_goals simp [Form.eval_ofNat e 0,r.before _ (by decide : 3 < 4),r.before _ (by decide : 2 < 4),
    r.before _ (by decide : 1 < 4)]

end J2.ThreeEightyNine.Quartic
