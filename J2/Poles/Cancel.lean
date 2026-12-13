module

public import J2.Poles.Gather

/-! # Amplitudes and cancellation among roots of the same order -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K]

def amplitude (f : Polynomial K) (k : ℕ) (z : K) := (f.comp (X+C z)).coeff k

theorem amplitude_factor {f g : Polynomial K} {k : ℕ} {z : K}
    (h : f = (X-C z)^k*g) : amplitude f k z = g.eval z := by
  have hh := coeff_X_pow_mul (g.comp (X+C z)) k 0
  rw [zero_add] at hh
  rw [amplitude,h,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,hh,
    coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add]

variable {f : Polynomial K} {k p : ℕ}

def Cancel (f : Polynomial K) (xs : List K) (k p : ℕ) :=
  ∃ (c : K) (w : K → K), c ≠ 0 ∧ (xs.map w).sum = 0 ∧
    ∀ z ∈ xs, w z ^ p * amplitude f k z ^ k = c

theorem Cancel.singleton {z : K} (h : Cancel f [z] k p) (hp : 0 < p) : False := by
  obtain ⟨c,w,hc,hs,he⟩ := h
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hs
  exact hc (by rw [← he z (by simp),hs,zero_pow hp.ne',zero_mul])

end J2
