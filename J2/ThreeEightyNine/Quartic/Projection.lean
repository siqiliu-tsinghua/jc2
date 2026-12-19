module

public import J2.ThreeEightyNine.Quartic.Readback

/-! # Only the univariate projection and two coordinate identities are needed -/

@[expose] public section
namespace J2.ThreeEightyNine.Quartic
open Check.Box

variable {K : Type*} [Field K] [CharP K 61] {e : Env K}

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem at_infinity (h : Zeroes e degenerate) (hn : e.z ≠ 0) : False := by
  have ht := Form.verified e (by decide : 0 < 61) (by decide) degenerate_ok
  rw [Form.eval_sub,Form.eval_power,Form.eval_third,h.dot_zero,sub_zero] at ht
  exact pow_ne_zero 13 hn ht

private theorem last_eval (h : Powers e (Form.eval e start) stages) :
    Form.eval e stage109 = Form.eval e start*e.x^109 := by
  have ht := Form.verified e (by decide : 0 < 61) (by decide) lastVector_ok
  have hs := Form.verified e (by decide : 0 < 61) (by decide) lastPower_ok
  rw [Form.eval_sub,Form.eval_power,Form.eval_fst,sub_eq_zero] at hs
  rw [Form.eval_sub,sub_eq_zero,lastVector,Form.project_eval h,
    show stages.length = 110 from rfl,hs] at ht
  exact ht.symm

theorem projection (h : Zeroes e equations) (hn : e.z ≠ 0) :
    Form.eval e rel = 0 ∧ Form.eval e second = e.y ∧ Form.eval e third = e.z := by
  have hs : Powers e (Form.eval e start) stages :=
    h.powers (by decide : 0 < 61) (by decide) allSteps
  have ht : Form.eval e start ≠ 0 := by
    rw [start,Form.eval_power,Form.eval_third]
    exact pow_ne_zero 5 hn
  have hh : stages.length = 110 := rfl
  have h₀ := Form.verified e (by decide : 0 < 61) (by decide) rel_ok
  have h₁ := Form.verified e (by decide : 0 < 61) (by decide) second_ok
  have h₂ := Form.verified e (by decide : 0 < 61) (by decide) third_ok
  rw [Form.eval_sub,Form.eval_sub,Form.eval_mul,Form.eval_fst,last_eval hs,
    Form.project_eval hs,hh,h.dot_zero,sub_zero] at h₀
  rw [Form.eval_sub,Form.eval_sub,Form.eval_mul,Form.eval_snd,
    Form.project_eval hs,hh,h.dot_zero,sub_zero,sub_eq_zero] at h₁
  rw [Form.eval_sub,Form.eval_sub,Form.eval_mul,Form.eval_third,
    Form.project_eval hs,hh,h.dot_zero,sub_zero,sub_eq_zero] at h₂
  refine ⟨?_,mul_left_cancel₀ ht h₁.symm,mul_left_cancel₀ ht h₂.symm⟩
  rw [rel,Form.eval_sub,Form.eval_power,Form.eval_fst]
  apply mul_left_cancel₀ ht
  rw [mul_zero,mul_sub,pow_succ]
  rw [← mul_assoc,mul_comm _ e.x]
  exact h₀

omit [CharP K 61] in
theorem series_eval {e' : Env K} (hx : e.x = e'.x) (n c : ℕ) :
    Form.eval e (Form.series n c) = Form.eval e' (Form.series n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Form.series,Form.eval_add,Form.eval_add,Form.eval_mul,Form.eval_mul,Form.eval_fst,
      Form.eval_fst,hx,ih]
    rfl

end J2.ThreeEightyNine.Quartic
