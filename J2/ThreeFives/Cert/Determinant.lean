module

public import J2.ThreeFives.Cert.Read

/-! # Verify the seventh equation by expanding its four-row determinant -/

@[expose] public section
namespace J2.ThreeFives.Cert
open Check

open TwoHundred.Seven (minor det4)

def colA (i : ℕ) := quad (weightA 3) i
def colB (i : ℕ) := quad (weightB 3) i
def colC (i : ℕ) := quad weightC (i+1)

def diff (a b : Check.Sum) := add a (times (1,-1) b)

def ab (i j : ℕ) := diff (mul (colA i) (colB j)) (mul (colA j) (colB i))

def dt (i j : ℕ) :=
  diff (mul (colC i) (colD j)) (mul (colC j) (colD i))

def expansion :=
  add (diff (add (add (diff (mul (ab 0 1) (dt 2 3)) (mul (ab 0 2) (dt 1 3)))
    (mul (ab 0 3) (dt 1 2))) (mul (ab 1 2) (dt 0 3))) (mul (ab 1 3) (dt 0 2)))
    (mul (ab 2 3) (dt 0 1))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem expand_test : modZero 71 (diff expansion delta) = true := by
  decide +kernel

variable {K : Type*} [Field K] {f g H : Polynomial K}

theorem eval_diff (σ : ℕ → K) (a b : Check.Sum) :
    eval σ (diff a b) = eval σ a-eval σ b := by
  rw [diff,eval_add,eval_times,value_one]
  push_cast
  ring

theorem read_delta [CharP K 71] (h : Reduced f g H) : eval (point f) delta = 0 := by
  have he := eval_modZero (σ := point f) expand_test
  rw [eval_diff,sub_eq_zero] at he
  rw [← he,← h.compat]
  simp only [expansion,ab,dt,eval_add,eval_diff,eval_mul,colA,colB,colC,read_quad h,
    read_tail h,ThreeFives.delta,det4,minor]

end J2.ThreeFives.Cert
