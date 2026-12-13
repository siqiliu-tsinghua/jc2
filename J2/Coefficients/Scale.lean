module

public import J2.Coefficients.Leading

/-! # Polynomial scaling of the second variable -/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {r : Polynomial K} {n : ℕ}

def scaleY (r : Polynomial K) := subst (x K) (along r*y K)

theorem along_dx (r : Polynomial K) : pderiv 0 (along r) = along (Polynomial.derivative r) := by
  apply slice_ext
  intro n
  rw [slice_dx,slice_along,slice_along]
  split <;> simp

theorem slice_scaleY (r : Polynomial K) (P : Plane K) (j : ℕ) :
    slice (scaleY r P) j = r^j*slice P j := by
  have hs {ι : Type} (s : Finset ι) (f : ι → Plane K) :
      slice (∑ t ∈ s, f t) j = ∑ t ∈ s, slice (f t) j := by
    simp [slice,stripe]
  rw [P.as_sum,map_sum,hs,hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [monomial_pair,scaleY,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    mul_pow,← map_pow,slice_scale,mul_left_comm (x K^_),slice_along_mul,slice_scale,slice_xy]
  split
  · subst j; ring
  · ring

theorem scaleY_injective (hr : r ≠ 0) : Function.Injective (scaleY r) := by
  intro U V h
  apply slice_ext
  intro j
  apply mul_left_cancel₀ (pow_ne_zero j hr)
  rw [← slice_scaleY,← slice_scaleY,h]

theorem scaleY_dvd (hn : r ≠ 0) (hp : Bound (axis 1) P n) (hr : ∀ j : ℕ, j ≤ n → r^j ∣ slice P j) :
    ∃ Q : Plane K, scaleY r Q = P := by
  have hd (j : ℕ) : r^j ∣ slice P j := by
    rcases le_or_gt j n with h|h
    · exact hr _ h
    · rw [hp.slice_zero (by omega)]; exact dvd_zero _
  choose q hq using hd
  refine ⟨∑ j ∈ Finset.range (n+1), along (q j)*y K^j,?_⟩
  apply slice_ext
  intro j
  rw [slice_scaleY]
  have hs {ι : Type} (s : Finset ι) (f : ι → Plane K) :
      slice (∑ t ∈ s, f t) j = ∑ t ∈ s, slice (f t) j := by
    simp [slice,stripe]
  rw [hs,Finset.sum_eq_single j]
  · rw [slice_along_term,ite_eq_left rfl,← hq]
  · intro i _ hi
    rw [slice_along_term,ite_eq_right hi]
  · intro hj
    rw [slice_along_term,ite_eq_left rfl]
    have := Finset.mem_range.not.mp hj
    exact (mul_eq_zero.mp ((hq j).symm.trans (hp.slice_zero (by omega)))).resolve_left
      (pow_ne_zero _ hn)

theorem scaleY_dy (r : Polynomial K) (P : Plane K) :
    pderiv 1 (scaleY r P) = scaleY r (pderiv 1 P)*along r := by
  rw [scaleY,pderiv_subst,pderiv_mul,along_dy,y,pderiv_X_self,x,pderiv_X_of_ne (by decide)]
  ring

theorem scaleY_dx (r : Polynomial K) (P : Plane K) :
    pderiv 0 (scaleY r P) = scaleY r (pderiv 0 P)+
      scaleY r (pderiv 1 P)*(along (Polynomial.derivative r)*y K) := by
  rw [scaleY,pderiv_subst,pderiv_mul,along_dx,x,pderiv_X_self,y,pderiv_X_of_ne (by decide)]
  ring

theorem scaleY_along (r s : Polynomial K) : scaleY r (along s) = along s := by
  apply slice_ext
  intro j
  rw [slice_scaleY,slice_along]
  split
  · subst j; simp
  · simp

theorem along_ne {s : Polynomial K} (hs : s ≠ 0) : along s ≠ (0 : Plane K) := by
  intro hz
  have := slice_along s 0
  rw [hz,slice_zero,ite_eq_left rfl] at this
  exact hs this.symm

end J2
