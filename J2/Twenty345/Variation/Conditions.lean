module

public import J2.Twenty345.Variation.Trace

/-! # Six simultaneous coefficient constraints on a monic quintic -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

open TwoFiftyFive.Triple ClockReduction
variable {ι K : Type*} [Field K] {s : Finset ι} {x y : ι → K} {m : ι → ℕ}
    {A B F H L G W : K[X]} {z a b c d : K}

structure Conditions (F : K[X]) : Prop where
  monic : F.Monic
  degree : F.natDegree = 5
  unit : F.coeff 0 ≠ 0
  trace : ∀ j : ℕ, j = 2 ∨ j = 11 ∨ j = 12 →
    (derivative F*X^j*(X^17 /ₘ F)).coeff 16 = 0
  test : ∀ j : ℕ, j ≤ 2 →
    (X*act (X^17 /ₘ F) (X^j)*(X^17 /ₘ F)).coeff 16 = 0

namespace State
variable (h : State s x a)
include h

theorem low {j : ℕ} (hj : j < 4) : ∑ i ∈ s, x i^(11+j) = 0 := by
  have hl := h.moment (B := X^j) (by rw [natDegree_X_pow];omega)
  simp only [eval_pow,eval_X,coeff_X_pow,ite_eq_right (by omega : 4 ≠ j),mul_zero] at hl
  simpa only [pow_add] using hl

variable [CharP K 7]

theorem square : ∑ i ∈ s, x i^2 = 0 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply frobenius_inj K 7
  rw [map_sum,map_zero]
  simpa only [frobenius_def,← pow_mul] using h.low (j := 3) (by decide)

theorem conditions : Conditions (sites s x) := by
  have hd := (sites_degree s x).trans h.size
  refine ⟨sites_monic ..,hd,h.nonzero,?_,?_⟩
  · intro j hj
    have hm : (derivative (sites s x)*X^j).natDegree ≤ 16 := by
      apply natDegree_mul_le.trans
      rw [natDegree_X_pow]
      have := natDegree_derivative_le (sites s x)
      omega
    have hz : ∑ i ∈ s, x i^j = 0 := by
      rcases hj with rfl|rfl|rfl
      · exact h.square
      · exact h.low (j := 0) (by decide)
      exact h.low (j := 1) (by decide)
    apply mul_left_cancel₀ h.unit
    rw [← h.extract hm,← hz,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eval_mul,eval_pow,eval_X,sites_derivative _ hi,← mul_assoc,h.value i hi]
  · intro j hj
    let W := X^17 /ₘ sites s x
    have hw : W.natDegree = 12 := by
      unfold W;rw [natDegree_divByMonic _ (sites_monic ..),hd,natDegree_X_pow]
    have hm : (X*act W (X^j)).natDegree ≤ 16 := by
      have hp := natDegree_derivative_le W
      have hq := natDegree_derivative_le ((X:K[X])^j)
      rw [natDegree_X_pow] at hq
      refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_X.le
        ((natDegree_add_le ..).trans (max_le ?_ ?_))).trans
        (show 1+15 ≤ 16 by decide)) <;>
        refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans ?_) <;>
        simp only [natDegree_ofNat,natDegree_X_pow] <;> omega
    apply mul_left_cancel₀ h.unit
    rw [← h.extract hm,mul_zero,← h.vanish (X^j) (by rw [natDegree_X_pow];omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eval_mul,eval_X,eval_pow,eval_X]
    unfold W
    ring

end State

end J2.Twenty345.Variation
