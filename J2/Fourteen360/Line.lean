module

public import J2.Fourteen360.Rows

/-! # The source contributes one column through layer eight -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Fold

variable {K : Type*} [Field K] {F G : Series K} {P Q : Plane K}
    {L b e J : K} {k m i j : ℕ}

private theorem delayed (P : Plane K) (j m : ℕ) :
    entry (x K*P) m j = delay (fun i => entry P i j) m := by
  cases m with
  | zero => simpa [delay] using entry_x_pow_mul (by decide : 0 < 1) P j
  | succ m => simpa [delay] using entry_pad P m j 1

private theorem source (hb : b ≠ 0) (e J : K) (hk : k ≤ 15) (hm : m ≤ 8) :
    entry (-(y K*target b e J)) m (16-k) =
      if k = 11 then b*(-J*b^5*((6:ℕ).choose m:K)*(b⁻¹)^m) else 0 := by
  let Z := -(C J*(x K+C b)^6*y K*(C e^2*x K^10-2*C e*y K^2))
  rw [show -(y K*target b e J) =
      C (-J)*((x K+C b)^6*y K^5)+x K^10*Z by unfold Z target; rw [map_neg]; ring,
    entry_add,entry_x_pow_mul (by omega),add_zero,entry_scale,
    show (x K+C b)^6 = along ((Polynomial.X+Polynomial.C b)^6) by simp,
    ← slice_coeff,slice_along_term]
  by_cases he : k = 11
  · subst k
    rw [ite_eq_left (by decide),Polynomial.coeff_X_add_C_pow,ite_eq_left rfl]
    by_cases h : m ≤ 6
    · rw [← mul_assoc b _ ((b⁻¹)^m),inv_pow,← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ hb)]
      have hh := pow_add b (6-m) m
      rw [Nat.sub_add_cancel h] at hh
      linear_combination J*((6:ℕ).choose m:K)*hh
    simp [Nat.choose_eq_zero_of_lt (by omega : 6 < m)]
  rw [ite_eq_right (by omega),Polynomial.coeff_zero,mul_zero,ite_eq_right he]

theorem Raw.line (h : Raw P Q b e J) (hk : k ≤ 15) (hm : m ≤ 8) :
    leftSide (rev 6 P) (rev 10 Q) b⁻¹ k m =
      if k = 11 then -J*b^5*((6:ℕ).choose m:K)*(b⁻¹)^m else 0 := by
  have hj : -(y K*target b e J) =
      C b*(-(y K*localJac 9 15 P Q))+x K*(-(y K*localJac 12 20 P Q)) := by
    rw [← h.equation,bracket]
    ring
  have ht := source h.unit e J hk hm
  rw [hj,entry_add,entry_scale,delayed] at ht
  have hr (u v : ℕ) := rev_jac h.first h.second (by omega : k ≤ 16) u v
  rw [leftSide,hr 9 15,funext (hr 12 20)]
  apply mul_left_cancel₀ h.unit
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ h.unit,one_mul]
  split_ifs at ht ⊢ <;> simpa using ht

end J2.Fourteen360
