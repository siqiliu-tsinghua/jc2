module

public import J2.FourHundred.FifteenThreeMatch

/-! # Two necessary negative coefficients of the binomial model -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

variable [CharZero K]

theorem Mirror.minus_one (h : Mirror P Q J) (k : Match P Q V 11) :
    (coeffX V 11).natDegree ≤ 0 ∧ coeffX V 11 ≠ 0 := by
  have he := action_head h.start k.low
  rw [action_sub,coeffX_sub,h.eleven,coeffX_vanish k.error (by decide),sub_zero,
    coeffX_sub,h.bound.coeffX_zero (by decide),zero_sub] at he
  have hd := euler_degree (neg_eq_iff_eq_neg.mp he.symm)
    (n:=0) (by simp) (by intro i hi; omega)
  rw [natDegree_neg] at hd
  refine ⟨hd,?_⟩
  intro hz
  have hj := h.nz
  simp [hz,eulerOp,hj] at he

omit [CharZero K] in
private theorem twice (P : Plane K) (n : ℕ) : coeffX (3*P) n = 3*coeffX P n := by
  simpa using coeffX_nat 3 P n

omit [CharZero K] in
private theorem shifted (A B : Plane K) (ha : border A = 1) (hb : coeffX A 1 = 0)
    (hc : border B = C a) :
    coeffX (action 5 A (x K^11*B)) 13 =
      -eulerOp 39 6 (coeffX B 2)+C a*(X*derivative (coeffX A 2)-23*coeffX A 2) := by
  rw [action_pad,show 13 = 11+2 from rfl,coeffX_pad,coeffX_add,coeffX_nat,
    action,mul_assoc 3,mul_assoc (↑(5:ℕ):Plane K),coeffX_sub,coeffX_add,
    coeffX_sub,twice,coeffX_nat,sub_mul (yy A),mul_assoc 3,coeffX_sub,twice]
  simp only [coeffX_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    coeff_drift,coeff_yy,coeff_xx]
  norm_num [ha,hb,hc,eulerOp]
  ring

omit [CharZero K] in
private theorem small_corr (a : K) (hf : f.natDegree ≤ 1) :
    (C a*(X*derivative f-23*f)).natDegree ≤ 1 := by
  apply (natDegree_C_mul_le ..).trans
  refine natDegree_sub_le _ _ |>.trans (max_le ?_ ?_)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [coeff_X_mul,coeff_derivative,coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  · compute_degree; omega

theorem Mirror.minus_three (h : Mirror P Q J) (k : Match P Q V 11) :
    (coeffX V 13).natDegree = 6 := by
  have hd := (h.minus_one k).1
  obtain ⟨B,hB⟩ := k.low
  have hz := congrArg (fun U => coeffX U 11) hB
  change coeffX _ _ = coeffX _ _ at hz
  rw [coeffX_of_pad,coeffX_sub,h.bound.coeffX_zero (by decide),zero_sub] at hz
  have hc : border B = C ((border B).coeff 0) :=
    eq_C_of_natDegree_eq_zero (by rw [← hz,natDegree_neg]; omega)
  have he := congrArg (fun U => coeffX U 13) (congrArg (action 5 P) hB)
  change coeffX _ _ = coeffX _ _ at he
  rw [action_sub,coeffX_sub,coeffX_vanish k.error (by decide),sub_zero,
    shifted P B h.start h.flat hc] at he
  have hv : (eulerOp 39 6 (coeffX B 2)).natDegree = 6 := by
    rw [show eulerOp 39 6 (coeffX B 2) =
        C ((border B).coeff 0)*(X*derivative (coeffX P 2)-23*coeffX P 2)-
        coeffX (action 5 P Q) 13 by rw [he]; ring,
      natDegree_sub_eq_right_of_natDegree_lt
        ((small_corr _ h.first).trans_lt (by rw [h.thirteen]; decide)),h.thirteen]
  have hu : (coeffX B 2).natDegree = 6 := by
    apply le_antisymm (euler_degree rfl hv.le (by intro i hi; omega))
    apply le_natDegree_of_ne_zero
    intro hn
    have ht : (eulerOp 39 6 (coeffX B 2)).coeff 6 ≠ 0 := by
      rw [← hv]
      exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt
        (by rw [hv]; decide : 0 < (eulerOp 39 6 (coeffX B 2)).natDegree))
    rw [coeff_eulerOp,hn,mul_zero] at ht
    contradiction
  have hs := congrArg (fun U => coeffX U 13) hB
  change coeffX _ _ = coeffX _ _ at hs
  rw [coeffX_sub,h.bound.coeffX_zero (by decide),zero_sub,show 13 = 11+2 from rfl,coeffX_pad] at hs
  rw [← hs,natDegree_neg] at hu
  exact hu

end J2.FourHundred.FifteenThree
