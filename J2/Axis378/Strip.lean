module

public import J2.Axis378.Flow

/-! # Reading the highest surviving contribution to the vector field -/

@[expose] public section
noncomputable section
namespace J2.Axis378
open Residue Poles
open scoped Classical

open IntegralAxis IntegralThree TwoRoots MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T : Plane K} {f g A B R : Polynomial K}
    {z a b c d u v w J : K} {i j m n k e : ℕ}

variable {D : Plane K}

/-- A term from a lower row of the left factor must use a higher row
of the right factor without losing weight. -/
theorem leading_product (hp : Fits P (shape e m (3*e+m)))
    (hq : ∀ k l, j < l → 3*i+j ≤ 3*k+l → entry Q k l = 0) :
    entry (P*Q) (e+i) (m+j) = entry P e m*entry Q i j := by
  rw [entry_mul,← Finset.sum_product (f := fun d : ℕ × ℕ =>
    entry P d.1 d.2 * entry Q (e+i-d.1) (m+j-d.2)),
    Finset.sum_eq_single_of_mem (e,m) (by simp)]
  · simp
  rintro ⟨k,l⟩ h he
  simp at he h
  by_cases ht : entry P k l = 0
  · simp [ht]
  have hh : 3*k+l ≤ 3*e+m ∧ l ≤ m ∧ (l=m → k=e) := of_decide_eq_true (hp k l ht)
  have hl : l ≠ m := fun h => he (hh.2.2 h) h
  exact mul_eq_zero_of_right _ (hq _ _ (by simp; omega) (by simp; omega))

def shiftD : Mask := fun i j => decide (i+4*j ≤ 13)

theorem Source.shift (h : Source D) : Fits (x K*D) shiftD := by
  intro i j he
  cases i with
  | zero => exact (he (entry_base ..)).elim
  | succ i =>
    rw [entry_step] at he
    have hh : i+4*j ≤ 12 := of_decide_eq_true (h.fits i j he)
    exact decide_eq_true (by omega : i+1+4*j ≤ 13)

theorem higher (hd : Fits D shiftD) (hj : 1 < j) (hi : 28 ≤ 3*i+j) : entry D i j = 0 := by
  by_contra ht
  have hh : i+4*j ≤ 13 := of_decide_eq_true (hd i j ht)
  omega

theorem Flow.leading (h : Flow F U V D) (hf : Shape F 2 10 16) (hd : Fits D shiftD)
    (hj : 0 < j) (hi : 28 ≤ 3*i+j)
    (ih : ∀ k l, j < l → 28 ≤ 3*k+l → entry U k l = 0 ∧ entry V k (l+1) = 0) :
    2*entry U i j + 10*entry V i (j+1) = 16*entry D i j := by
  have he : Fits (pderiv 1 F) (shape 2 9 (3*2+9)) := by
    intro k l ht
    have hh := hf.fits.dy' k l ht
    simp only [dy,shape,decide_eq_true_eq] at hh ⊢
    omega
  have h₁ := leading_product (i := i) (j := j) (e := 2) (m := 10)
    (Q := U) hf.fits.θ' (fun k l hl hw => (ih k l hl (by omega)).1)
  have h₂ := leading_product (i := i) (j := j+1) (Q := V) he (by
    rintro k (_|l) hl hw
    · omega
    exact (ih k l (by omega) (by omega)).2)
  have h₃ := leading_product (i := i) (j := j) (e := 2) (m := 10)
    (Q := D) hf.fits (fun k l hl hw => higher hd (by omega) (by omega))
  rw [show 9+(j+1)=10+j by omega] at h₂
  have ha := congrArg (fun P => entry P (2+i) (10+j)) h.act
  simp only [entry_add,entry_scale,h₁,h₂,h₃,entry_θ,entry_dy] at ha
  apply mul_left_cancel₀ hf.high
  norm_num at ha
  linear_combination ha

end J2.Axis378
