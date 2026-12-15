module

public import J2.Variation.Contact

/-! # Sharp degree bounds for the first three variations from the radial equation -/

@[expose] public section
noncomputable section
namespace J2.Variation
open Polynomial Residue Cluster

variable {K : Type*} [Field K] {P Q U V W R T : Plane K}
    {f g p q e h : K[X]} {a c d J z : K} {i j n m l k : ℕ}


variable {D B : Plane K}

theorem FieldEq.divergence (h : FieldEq P D B) (hi : i ≤ 14) :
    derivative (coeffX D i) + (↑(14-i:ℕ) : K[X])*coeffX B i = 0 := by
  have he := congrArg (fun T => coeffX T i) h.area
  rw [coeffX_add,coeffX_dy,coeffX_radial] at he
  rw [Nat.cast_sub hi]
  simpa [coeffX,slice] using he

theorem FieldEq.slices (h : FieldEq P D B) (i : ℕ) :
    i*coeffX P i = ∑ k ∈ Finset.range (i+1),
      (coeffX D k * derivative (coeffX P (i-k))
        + coeffX B k * ((6-↑(i-k:ℕ)) * coeffX P (i-k))) := by
  have he := congrArg (fun T => coeffX T i) h.flow
  rw [diff_coeff,coeffX_add,coeffX_mul,coeffX_mul] at he
  simpa only [coeffX_dy,coeffX_radial,Int.cast_ofNat,Finset.sum_add_distrib] using he

theorem Data.lead (h : Data P D B)
    (hh : ∀ k < i, (coeffX D k).natDegree ≤ k+1 ∧ (coeffX B k).natDegree ≤ k) :
    (coeffX D i * derivative (border P)+coeffX B i * (6*border P)).natDegree ≤ 12+i := by
  have he := h.slices i
  rw [Finset.sum_range_succ,Nat.sub_self,coeffX_zero,Nat.cast_zero,sub_zero] at he
  rw [← sub_eq_iff_eq_add'.mpr he]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [← C_eq_natCast]
    exact (natDegree_C_mul_le ..).trans (h.low.coeffX_le (by decide) (by push_cast; omega))
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hki := Finset.mem_range.mp hk
  obtain ⟨hd,hb⟩ := hh k hki
  have hp : (coeffX P (i-k)).natDegree ≤ 12+(i-k) :=
    h.low.coeffX_le (by decide) (by push_cast; omega)
  apply (natDegree_add_le ..).trans
  apply max_le
  · exact natDegree_mul_le.trans ((Nat.add_le_add hd
      ((natDegree_derivative_le _).trans (Nat.sub_le_sub_right hp 1))).trans (by omega))
  rw [← C_eq_natCast,← map_ofNat C,← map_sub]
  exact natDegree_mul_le.trans ((Nat.add_le_add hb ((natDegree_C_mul_le ..).trans hp)).trans (by omega))

variable [CharZero K]

/-- The first possible cancellation of the leading term has degree twice
the complementary weight. The fourth-order gap lies strictly below that
threshold through the third variation. -/
theorem Data.degree (h : Data P D B) (hi : i ≤ 3) :
    (coeffX D i).natDegree ≤ i+1 ∧ (coeffX B i).natDegree ≤ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
  have hv := h.divergence (show i ≤ 14 by omega)
  have hd : (coeffX D i).natDegree ≤ i+1 := by
    by_contra! hh
    have hc : (coeffX D i).natDegree ≤ 16+i :=
      h.bound.coeffX_le (by decide) (by push_cast; omega)
    have hne : (14-i)* (border P).natDegree ≠ 6*(coeffX D i).natDegree := by
      rw [h.deg]; omega
    have ht := (GD.theta_degree (ne_zero_of_natDegree_gt (h.deg.trans_gt (show 0 < 12 by decide)))
      (ne_zero_of_natDegree_gt (lt_of_le_of_lt (Nat.zero_le _) hh)) hne).2
    have he : GD.theta (14-i) 6 (border P) (coeffX D i) =
        C (↑(14-i:ℕ):K) * (X*(coeffX D i*derivative (border P)+coeffX B i*(6*border P))) := by
      rw [GD.theta_eq,C_eq_natCast]
      norm_num
      linear_combination -6*X*border P*hv
    have hl := h.lead (i := i) (fun k hk => ih k hk (by omega))
    rw [he,h.deg] at ht
    have hm : 12+(coeffX D i).natDegree ≤ 1+(12+i) := by
      rw [← ht]
      exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le hl))
    omega
  refine ⟨hd,?_⟩
  have hb := congrArg natDegree (eq_neg_of_add_eq_zero_left hv)
  rw [natDegree_neg,← C_eq_natCast,natDegree_C_mul (by exact_mod_cast
    (by omega : 14-i ≠ 0))] at hb
  rw [← hb]
  exact (natDegree_derivative_le _).trans (by omega)

end J2.Variation
