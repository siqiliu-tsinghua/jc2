module

public import J2.Twenty345.Symmetry.Certificate

/-! # The clock forces the quintic to be a translate of a fifth power plus a constant -/

@[expose] public section
namespace J2.Twenty345.Symmetry
open Polynomial Check

variable {K : Type*} [Field K] [CharZero K]

namespace Elim

variable {σ : ℕ → K} {u p q f B C₀ D J : K}

theorem center_zero (h : Zeroes σ inputs) (hs : Check.eval σ source ≠ 0) : value σ 2 = 0 := by
  have he := congrArg (Check.eval σ) checked
  rw [Check.eval_add,eval_times,h.grouped,add_zero,value_pow,Int.cast_neg,Int.cast_natCast] at he
  change -(denominator:K)*value σ 2^4*Check.eval σ source = 0 at he
  have hd : (denominator:K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  exact eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hs)).resolve_left (neg_ne_zero.mpr hd))

private def row (i : ℕ) : Check.Sum := inputs[i]?.getD []

omit [CharZero K] in
private theorem vanish (h : Zeroes σ inputs) (i : ℕ) : Check.eval σ (row i) = 0 := by
  unfold row
  cases he : inputs[i]? with
  | none => rfl
  | some v => exact h v (List.mem_of_getElem? he)

private theorem tail (h : Params σ u p q f B C₀ D) (hB : 1+B ≠ 0)
    (hz : Zeroes σ inputs) (hs : Check.eval σ source ≠ 0) :
    u = 0 ∧ p = 0 ∧ q = 0 ∧ D = 0 := by
  have hu := center_zero hz hs
  have hd := vanish hz 13
  rw [← eval_remove hu,show remove 2 (row 13) = [(17,5),(11*17,5)] by decide +kernel,
    Check.eval,Check.eval,Check.eval,value_mul,h.hB] at hd
  have hD : value σ 17 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (5:K) ≠ 0) hB)
    push_cast at hd
    linear_combination hd
  rw [← eval_remove hu,← eval_remove hD,
    show remove 17 (remove 2 source) = [(11*13*7^3,-5)] by decide +kernel,
    Check.eval,Check.eval,value_mul,value_mul,value_pow,h.hB,h.hC,h.hf] at hs
  have hn : B*C₀*f^2 ≠ 0 := by
    intro he
    apply hs
    push_cast
    linear_combination -5*f*he
  have hq := vanish hz 0
  rw [← eval_remove hu,← eval_remove hD,
    show remove 17 (remove 2 (row 0)) = [(11*13*7^2*5,-14)] by decide +kernel,
    Check.eval,Check.eval,value_mul,value_mul,value_mul,value_pow,h.hB,h.hC,h.hf,add_zero] at hq
  have hq' : value σ 5 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left (by norm_num))).resolve_left hn
  have hp := vanish hz 2
  rw [← eval_remove hu,← eval_remove hD,← eval_remove hq',
    show remove 5 (remove 17 (remove 2 (row 2))) = [(11*13*7^2*3,-12)] by decide +kernel,
    Check.eval,Check.eval,value_mul,value_mul,value_mul,value_pow,h.hB,h.hC,h.hf,add_zero] at hp
  have hp' : value σ 3 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (by norm_num))).resolve_left hn
  exact ⟨h.hu.symm.trans hu,h.hp.symm.trans hp',h.hq.symm.trans hq',h.hD.symm.trans hD⟩

end Elim

theorem force (u p q f B C₀ D J : K) (hJ : J ≠ 0) (hB : 1+B ≠ 0)
    (he : 7*derivative (F u p q f)*L u p q f B*G u p q f C₀ D -
      F u p q f*derivative (L u p q f B)*G u p q f C₀ D -
      5*F u p q f*L u p q f B*derivative (G u p q f C₀ D) = C J) :
    u = 0 ∧ p = 0 ∧ q = 0 ∧ D = 0 := by
  obtain ⟨σ,h⟩ := Elim.assign u p q f B C₀ D
  obtain ⟨hz,hs⟩ := Elim.constraints (σ := σ) (J := J) (by rw [← he];exact h.encode)
  exact Elim.tail h hB hz (hs.trans_ne hJ)

end J2.Twenty345.Symmetry
