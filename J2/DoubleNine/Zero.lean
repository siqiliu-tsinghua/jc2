module

public import J2.Coefficients.Window
public import J2.Local.Perturbed

/-! # The zero position gains two missing terms by the bracket equations -/

@[expose] public section
noncomputable section
namespace J2.DoubleNine
open MvPolynomial Window

variable {K : Type*} [Field K] [CharZero K] {P Q : Plane K}

set_option maxHeartbeats 1100000 in
theorem deepen (hp : Bound (inward (↑(4:ℕ)) (↑(1:ℕ))) P (-(↑(9:ℕ):ℤ)))
    (hq : Bound (inward (↑(4:ℕ)) (↑(1:ℕ))) Q (-(↑(12:ℕ):ℤ)))
    (hf : Starts P 3) (hg : Starts Q 4) (hj : x K^10 ∣ localJac 9 12 P Q) :
    Bound (inward 5 2) P (-15) := by
  obtain ⟨W,hw⟩ := hj
  have early (i j : ℕ) (hi : i < 10) : entry (y K*localJac 9 12 P Q) i j = 0 := by
    rw [hw,mul_left_comm,entry_x_pow_mul hi]
  have hQ04 : entry Q 0 4 ≠ 0 := mem_support_iff.mp hg.mem
  have hQ03 : entry Q 0 3 = 0 := by
    by_contra hn
    have := hg.le (mem_support_iff.mpr hn) (idx_left _ _)
    rw [idx_right] at this
    contradiction
  have h1 : -6*entry P 0 3*entry Q 1 3 + 8*entry P 1 2*entry Q 0 4 = 0 := by
    have he := early 1 6 (by decide)
    rw [jacobian hp hq,show pairs 4 1 9 12 1 6 = [(0,3),(1,2),(1,3)] by decide +kernel] at he
    norm_num [hQ03] at he
    linear_combination he
  have h2 : 2*entry P 1 2*entry Q 1 3 = 0 := by
    have he := early 2 5 (by decide)
    rw [jacobian hp hq,show pairs 4 1 9 12 2 5 = [(1,2),(2,2)] by decide +kernel] at he
    norm_num [hQ03] at he
    rw [mul_assoc,mul_eq_zero.mpr he,mul_zero]
  have hP12 : entry P 1 2 = 0 := by
    by_contra hn
    have hQ13 : entry Q 1 3 = 0 := by
      apply mul_left_cancel₀ hn
      linear_combination h2 / 2
    rw [hQ13] at h1
    exact mul_ne_zero hn hQ04 (by linear_combination h1 / 8)
  have hQ13 : entry Q 1 3 = 0 := by
    by_contra hn
    rw [hP12] at h1
    have ha : entry P 0 3 = 0 :=
      (mul_eq_zero.mp (show entry P 0 3*entry Q 1 3 = 0 by linear_combination -h1 / 6)).resolve_right hn
    exact (mem_support_iff.mp hf.mem) ha
  have h3 : -3*entry P 0 3*entry Q 2 3 + 4*entry P 2 2*entry Q 0 4 = 0 := by
    have he := early 2 6 (by decide)
    rw [jacobian hp hq,show pairs 4 1 9 12 2 6 = [(0,3),(1,2),(1,3),(2,2),(2,3)] by decide +kernel] at he
    norm_num [hP12,hQ13,hQ03] at he
    linear_combination he
  have h4 : -6*entry P 0 3*entry Q 4 2 + entry P 2 2*entry Q 2 3 = 0 := by
    have he := early 4 5 (by decide)
    rw [jacobian hp hq,show pairs 4 1 9 12 4 5 = [(0,3),(1,2),(2,2),(3,2),(4,2)] by decide +kernel] at he
    norm_num [hP12,hQ13,hQ03] at he
    linear_combination he
  have h5 : -2*entry P 2 2*entry Q 4 2 = 0 := by
    have he := early 6 4 (by decide)
    rw [jacobian hp hq,show pairs 4 1 9 12 6 4 = [(1,2),(2,2),(5,1),(6,1)] by decide +kernel] at he
    norm_num [hP12,hQ13,hQ03] at he
    rw [mul_assoc,mul_eq_zero.mpr he,mul_zero]
  have hP22 : entry P 2 2 = 0 := by
    by_contra hn
    have hx : entry Q 4 2 = 0 := by
      apply mul_left_cancel₀ hn
      linear_combination -h5 / 2
    rw [hx] at h4
    have hy : entry Q 2 3 = 0 := (mul_eq_zero.mp (by simpa using h4 :
      entry P 2 2*entry Q 2 3 = 0)).resolve_left hn
    rw [hy] at h3
    exact mul_ne_zero hn hQ04 (by linear_combination h3 / 4)
  intro i hi
  have ht := hp i hi
  rw [wt_inward] at ht ⊢
  by_contra! hh
  have he : i = idx 1 2 ∨ i = idx 2 2 := by
    rcases show i 0 = 1 ∨ i 0 = 2 by omega with h|h
    · exact .inl (exp_ext (by rw [idx_left,h]) (by rw [idx_right]; omega))
    · exact .inr (exp_ext (by rw [idx_left,h]) (by rw [idx_right]; omega))
  rcases he with rfl|rfl
  · exact mem_support_iff.mp hi hP12
  · exact mem_support_iff.mp hi hP22

end J2.DoubleNine
