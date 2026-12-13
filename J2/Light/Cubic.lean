module

public import J2.Light.Derivative

/-! # The Hessian of a cubic at a light center

The fourth and third coefficients cancel. Thus local order 4a on the
Hessian forces a global factor X^(2a), irrespective of the center.
-/

@[expose] public section
noncomputable section
namespace J2.Light
open MvPolynomial

variable {K : Type*} [Field K] {P : Plane K} {a : ℕ}

def cubic (P : Plane K) : Plane K :=
  (↑(3:ℕ):Plane K)*(P*pderiv 1 (pderiv 1 P))-
    (↑(2:ℕ):Plane K)*(pderiv 1 P*pderiv 1 P)

theorem cubic_bound (h : Bound (axis 1) P (↑(3:ℕ))) :
    Bound (axis 1) (cubic P) (↑(2:ℕ)) := by
  have ht : Bound (axis 1) (cubic P) 4 := by
    have h₁ : Bound (axis 1) (pderiv 1 P) 2 := h.partial 1
    have h₂ : Bound (axis 1) (pderiv 1 (pderiv 1 P)) 1 := h₁.partial 1
    rw [cubic,← map_natCast C,← map_natCast C]
    exact ((h.mul h₂).C_mul _).sub ((h₁.mul h₁).C_mul _)
  have hz (i : ℕ) (hi : 3 < i) := h.slice_zero (j := i) (by omega)
  apply horizontal_bound
  intro i hi
  by_cases hl : 4 < i
  · exact ht.slice_zero (by omega)
  have he : i = 3 ∨ i = 4 := by omega
  rw [cubic,slice_sub,slice_nat,slice_nat]
  rcases he with rfl | rfl <;>
    simp only [slice_mul,Finset.sum_range_succ,Finset.sum_range_zero,
      slice_dy] <;> norm_num [hz] <;> ring

theorem cubic_zero (P : Plane K) :
    slice (cubic P) 0 = 2*(3*slice P 0*slice P 2-slice P 1^2) := by
  rw [cubic,slice_sub,slice_nat,slice_nat]
  simp only [slice_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    slice_dy]
  push_cast
  ring

theorem Probe.cubic [CharZero K] (v : Probe K) (ha : 0 < a)
    (hb : Bound (axis 1) P (↑(3:ℕ))) (h : Deep a (3*a) (v.app P)) :
    Polynomial.X^(2*a) ∣ 3*slice P 0*slice P 2-slice P 1^2 := by
  have h₁ := v.dy (n := 2*a) ha (by rw [show 2*a+a = 3*a by omega]; exact h)
  have h₂ := v.dy (n := a) ha (P := pderiv 1 P) (by rw [show a+a = 2*a by omega]; exact h₁)
  have hh : Deep a (4*a) (v.app (Light.cubic P)) := by
    rw [Light.cubic,map_sub,map_mul,map_mul,map_mul,map_mul]
    apply Deep.sub
    · rw [show 4*a = 3*a+a by omega]
      exact (h.mul h₂).dvd (dvd_mul_left _ _)
    · rw [show 4*a = 2*a+2*a by omega]
      exact (h₁.mul h₁).dvd (dvd_mul_left _ _)
  obtain ⟨T,ht⟩ := v.divides hh (cubic_bound hb) (by omega : 2*a+a*2 ≤ 4*a)
  have he := cubic_zero P
  rw [ht,slice_x_pow_mul] at he
  rw [← (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num : (2:K) ≠ 0))).dvd_mul_left,
    map_ofNat,← he]
  exact dvd_mul_right _ _

end J2.Light
