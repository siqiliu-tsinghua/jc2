module

public import J2.TwoHundred.Seven.Read

/-! # Verify the seventh equation by expanding its four-row determinant -/

@[expose] public section
namespace J2.TwoHundred.Seven.Cert
open Check

def colA (i : ℕ) : Check.Sum := [(label (i+1),i+1)]
def colB (i : ℕ) : Check.Sum := [(label i,6-(i:ℤ))]
def colD : ℕ → Check.Sum
  | 1 => [(2,3)]
  | 2 => [(2*2,2)]
  | 3 => [(5,-9),(2*3,8),(2*(2*2),-2)]
  | _ => []

def diff (a b : Check.Sum) := add a (times (1,-1) b)

def ab (i j : ℕ) := diff (mul (colA i) (colB j)) (mul (colA j) (colB i))

def dt (i j : ℕ) :=
  diff (mul (colD i) (jetRow 5 3 label five (j+12)))
    (mul (colD j) (jetRow 5 3 label five (i+12)))

def expansion :=
  add (diff (add (add (diff (mul (ab 0 1) (dt 2 3)) (mul (ab 0 2) (dt 1 3)))
    (mul (ab 0 3) (dt 1 2))) (mul (ab 1 2) (dt 0 3))) (mul (ab 1 3) (dt 0 2)))
    (mul (ab 2 3) (dt 0 1))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem expand_test : modZero 29 (diff expansion delta) = true := by
  decide +kernel

variable {K : Type*} [Field K] {f g H : Polynomial K}

theorem eval_diff (σ : ℕ → K) (a b : Check.Sum) :
    eval σ (diff a b) = eval σ a-eval σ b := by
  rw [diff,eval_add,eval_times,value_one]
  push_cast
  ring

theorem eval_colA (h : Reduced f g H) (i : ℕ) :
    eval (point f) (colA i) = tangent f i := by
  simp [colA,eval,tangent,value_label h.four.f0 h.df]

theorem eval_colB (h : Reduced f g H) (i : ℕ) :
    eval (point f) (colB i) = level f i := by
  simp [colB,eval,level,value_label h.four.f0 h.df]

theorem eval_colD (f : Polynomial K) (i : ℕ) :
    eval (point f) (colD i) = shift f i := by
  match i with
  | 0 | i+4 => rfl
  | 1 | 2 | 3 =>
    simp only [colD,shift,eval,value_mul,value_prime _ (by decide : Nat.Prime 2),
      value_prime _ (by decide : Nat.Prime 3),value_prime _ (by decide : Nat.Prime 5),point]
    push_cast
    ring

theorem read_delta [CharP K 29] (h : Reduced f g H) : eval (point f) delta = 0 := by
  have he := eval_modZero (σ := point f) expand_test
  rw [eval_diff,sub_eq_zero] at he
  rw [← he,← h.compat]
  simp only [expansion,ab,dt,eval_add,eval_diff,eval_mul,eval_colA h,eval_colB h,eval_colD,
    read_tail h,Seven.delta,det4,minor]

end J2.TwoHundred.Seven.Cert
