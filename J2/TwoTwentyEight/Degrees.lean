module

public import J2.TwoTwentyEight.Width
public import J2.GD.Flux.Top

/-! # Degree bounds for the physical rows and their primitives -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R H : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K} {Z : Plane K} {ε : K} {i k l : ℕ} {D E U V : Polynomial K}

section
omit [CharZero K] [IsAlgClosed K]

theorem Rows.first_bound (r : Rows P M D E) (hm : Mother f M)
    (h : (coeffX P 1).natDegree ≤ 26+k) : D.natDegree ≤ k := by
  by_cases hd : D = 0
  · simp [hd]
  have hs := pow_ne_zero 12 (show span K ≠ 0 from span_monic.ne_zero)
  rw [r.first,natDegree_mul (mul_ne_zero hs hm.monic.ne_zero) hd,
    natDegree_mul hs hm.monic.ne_zero,natDegree_pow,span_degree,hm.degree] at h
  omega

theorem Rows.second_bound (r : Rows P M D E)
    (h : (coeffX P 2).natDegree ≤ 20+k) : E.natDegree ≤ k := by
  by_cases hd : E = 0
  · simp [hd]
  rw [r.second,natDegree_mul (pow_ne_zero _ span_monic.ne_zero) hd,
    natDegree_pow,span_degree] at h
  omega

theorem small_row (hp : MonicY P 32) (hi : i ≠ 0) :
    (coeffX P i).natDegree ≤ 31 := by
  apply Nat.le_of_lt_succ
  apply GD.degree_drop (hp.bound.horizontal_degree i) _ (by decide)
  rw [coeffX_coeff,← slice_coeff,hp.top,coeff_one,ite_eq_right hi]

theorem quadratic_degree (hp : Bound (dir 2 1) P 32)
    (hi : 2*i+k = 32) : (coeffX P i).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have := hp _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at this
  omega

end

omit [IsAlgClosed K] in
theorem Rows.bounds (r : Rows P M D E) (hm : Mother f M) (hp : Bound (axis 1) P 32)
    (hu : firstOp M U = D) (hv : secondOp M V = 9*D^2-16*E) :
    D.natDegree ≤ 6 ∧ E.natDegree ≤ 12 ∧ U.natDegree ≤ 10 ∧ V.natDegree ≤ 12 := by
  have hd := r.first_bound hm (k := 6) (hp.horizontal_degree _)
  have he := r.second_bound (k := 12) (hp.horizontal_degree _)
  refine ⟨hd,he,GD.twoFactor_bound (a := 2) (b := 9) (c := 1)
    span_monic.ne_zero hm.monic.ne_zero (by decide) (by rw [span_degree,hm.degree]) ?_,
    GD.twoFactor_bound (a := 4) (b := 19) (c := 5) span_monic.ne_zero hm.monic.ne_zero
      (by decide) (by rw [span_degree,hm.degree]) ?_⟩
  · rw [span_degree,hm.degree,← firstOp,hu]
    omega
  rw [span_degree,hm.degree,← secondOp,hv]
  have hl : (9*D^2-16*E).natDegree ≤ 12 := by
    rw [← map_ofNat C (n := 9),← map_ofNat C (n := 16)]
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans
      (by rw [natDegree_pow]; omega)) ((natDegree_C_mul_le ..).trans he))
  omega

end J2.TwoTwentyEight
