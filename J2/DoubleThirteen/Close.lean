module

public import J2.DoubleThirteen.Rear

/-! # Multiplicity ten at zero and at most two everywhere else -/

@[expose] public section
noncomputable section
namespace J2.DoubleThirteen
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L F D A W C₀ : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

variable [CharZero K] {c : K}

theorem shape (ha : a ≠ 0) (hw : w ≠ 0) (hs : a^2 ≠ w) :
    (small a w).natDegree = 7 ∧ (small a w).rootMultiplicity 0 = 5 ∧
    ∀ z : K, z ≠ 0 → (small a w).rootMultiplicity z ≤ 1 := by
  have hh : 1-w*(a^2)⁻¹ ≠ 0 := by
    rw [← div_eq_mul_inv,sub_ne_zero,ne_comm,Ne,div_eq_iff (pow_ne_zero _ ha),one_mul]
    exact hs.symm
  have hd : (residual a w).natDegree = 2 := by
    have ht : (C (1-w*(a^2)⁻¹)*X^2).natDegree = 2 := by
      rw [natDegree_C_mul hh,natDegree_X_pow]
    rw [residual,natDegree_sub_eq_left_of_natDegree_lt (by rw [ht,natDegree_C]; decide),ht]
  have hn := ne_zero_of_natDegree_gt (by omega : 0 < (residual a w).natDegree)
  have hc : (-(a^2))^13 ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ ha))
  have ht := mul_ne_zero (C_ne_zero.mpr hc) hn
  have he (t : K) : (small a w).rootMultiplicity t =
      5*(X:K[X]).rootMultiplicity t+(residual a w).rootMultiplicity t := by
    rw [small,← map_pow,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) ht),
      order_pow X_ne_zero,rootMultiplicity_mul ht,rootMultiplicity_C,zero_add]
  refine ⟨?_,?_,?_⟩
  · rw [small,← map_pow,natDegree_mul (pow_ne_zero _ X_ne_zero) ht,natDegree_C_mul hc,
      natDegree_X_pow,hd]
  · rw [he,simple_order (by simp : (X:K[X]).eval 0 = 0) (by simp),
      rootMultiplicity_eq_zero (by simp [IsRoot,residual,hw] : ¬ (residual a w).IsRoot 0)]
  intro t ht'
  rw [he,rootMultiplicity_eq_zero (by simpa [IsRoot] using ht' : ¬ (X:K[X]).IsRoot t),
    mul_zero,zero_add]
  by_cases hn : (residual a w).eval t = 0
  · apply le_of_eq
    exact simple_order hn (by
      simp only [residual,derivative_sub,derivative_C_mul,derivative_C,sub_zero,
        derivative_X_pow,eval_mul,eval_C,eval_X_pow]
      exact mul_ne_zero hh (mul_ne_zero (by norm_num) (pow_ne_zero _ ht')))
  rw [rootMultiplicity_eq_zero hn]
  decide

theorem Ready.board (h : Ready P Q a b c w J) :
    Board (adjusted a b c 66 P) (adjusted a b c 99 Q) := by
  obtain ⟨hd,hz,ht⟩ := shape h.hn h.hw h.sep
  have hn := ne_zero_of_natDegree_gt (by omega : 0 < (small a w).natDegree)
  have hu := rear_form h.first h.gridP h.topP rfl h.hn b c
  have hv := rear_form h.second h.gridQ h.topQ rfl h.hn b c
  refine ⟨positive_bound h.hn h.first h.gridP (m := 130) (k := 2) rfl h.last.first,
    positive_bound h.hn h.second h.gridQ (m := 195) (k := 3) rfl h.last.second,
    adjusted_bound h.first h.gridP a b c,adjusted_bound h.second h.gridQ a b c,
    ⟨_,_,_,_,div_ne_zero h.jn (by norm_num),inv_ne_zero (pow_ne_zero _ h.hn),h.jacobian⟩,
    ?_,?_,?_,?_⟩
  · rw [hu,natDegree_pow,hd]
  · rw [hv,natDegree_pow,hd]
  · rw [hu,order_pow hn,hz]
  intro z hn'
  rw [hu,order_pow hn]
  have := ht z hn'
  omega

theorem contradiction [IsAlgClosed K] (h : Input P Q H z) : False := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := ready h
  exact h.board.impossible

end J2.DoubleThirteen
