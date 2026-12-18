module

public import J2.Eight351.Verified

/-! # The first derivative of the reduced cubic clock at a simple node -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Cert
open Eightfold.Mother TripleClock

variable {K : Type*} [Field K] {σ : ℕ → K}
  {M R F G : K[X]} {z w d : K} {m n j k : ℕ}

variable {s x a p q : K} {b : Record}

def speed (z w x : K) := 3*x*x-2*(z+w)*x+z*w

def move (z w x : K) (M : K[X]) := speed z w x*(derivative M).eval x/M.eval x

theorem speed_eval (z w x : K) :
    (derivative (cubic z w)).eval x = speed z w x := by
  simp [cubic,speed,derivative_mul]
  ring

theorem second_eval (z w x : K) :
    (derivative (derivative (cubic z w))).eval x = 2*(3*x-z-w) := by
  simp [cubic,derivative_mul]
  ring

theorem simple (hz : z ≠ 0) (hw : w ≠ 0) (hne : z ≠ w) (hx : x ∈ [z,w,0]) :
    (cubic z w).eval x = 0 ∧ speed z w x ≠ 0 := by
  have hs : speed z w z = z*(z-w) := by unfold speed; ring
  have ht : speed z w w = w*(w-z) := by unfold speed; ring
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨by simp [cubic],hs.trans_ne (mul_ne_zero hz (sub_ne_zero.mpr hne))⟩
  · exact ⟨by simp [cubic],ht.trans_ne (mul_ne_zero hw (sub_ne_zero.mpr hne.symm))⟩
  exact ⟨by simp [cubic],by simpa [speed] using mul_ne_zero hz hw⟩

theorem units_at (h : clockOp (cubic z w) M R = C d) (hd : d ≠ 0) (hx : x ∈ [z,w,0]) :
    M.eval x ≠ 0 ∧ R.eval x ≠ 0 := by
  have hv : (cubic z w).eval x = 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> simp [cubic]
  have he := congrArg (eval x) h
  simp only [clockOp,eval_sub,eval_mul,hv,zero_mul,mul_zero,sub_zero,eval_C] at he
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul (he.trans_ne hd)),
    right_ne_zero_of_mul (he.trans_ne hd)⟩

variable [CharP K 19]

theorem differential (h : clockOp (cubic z w) M R = C d) (hx : (cubic z w).eval x = 0) :
    5*speed z w x*(derivative R).eval x*M.eval x +
      (13*(3*x-z-w)*M.eval x+6*speed z w x*(derivative M).eval x)*R.eval x = 0 := by
  have he := congrArg (eval x) (congrArg derivative h)
  simp only [clockOp,map_sub,derivative_mul,derivative_C,derivative_ofNat,eval_mul,eval_add,eval_sub,
    eval_zero,eval_ofNat,zero_mul,zero_add,hx,mul_zero,speed_eval,second_eval] at he
  apply mul_left_cancel₀ (show (2:K) ≠ 0 from by
    have h₀ : (19:K) = 0 := by simpa using CharP.cast_eq_zero K 19
    grind)
  linear_combination he

def Same (M R : K[X]) (x : K) := M.eval x = R.eval x ∧
    (derivative M).eval x = (derivative R).eval x

theorem At.agree (t : At b σ z w s x (move z w x M) p q)
    (hv : (cubic z w).eval x = 0) (hu : speed z w x ≠ 0)
    (h : clockOp (cubic z w) M R = C d) (hm : M.eval x ≠ 0)
    (hp : M.eval x = s^6*p) (hq : R.eval x = s^6*q) :
    Same (poly σ 6 b.left) M x ∧ Same (poly σ 6 b.right) R x := by
  have hn : move z w x M*M.eval x = speed z w x*(derivative M).eval x :=
    div_mul_cancel₀ _ hm
  have he := t.firstSlope
  have hf := t.secondSlope
  change speed z w x*_ = _ at he
  change 5*speed z w x*_+_ = 0 at hf
  rw [mul_assoc,← hp,hn] at he
  refine ⟨⟨t.first.trans hp.symm,mul_left_cancel₀ hu he⟩,
    t.second.trans hq.symm,?_⟩
  have h₅ : (5:K) ≠ 0 := by
    have h₀ : (19:K) = 0 := by simpa using CharP.cast_eq_zero K 19
    grind
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h₅ hu) hm)
  rw [mul_assoc (13*_+_) (s^6),← hq] at hf
  linear_combination M.eval x*hf - differential h hv - 6*R.eval x*hn

end Cert

end J2.Eight351
