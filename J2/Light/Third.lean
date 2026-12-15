module

public import J2.Light.Reflect

/-! # The third central coefficient at a light cubic -/

@[expose] public section
noncomputable section
namespace J2.Light
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {a m : ℕ}

/-- The cubic covariant obtained by bracketing a cubic with its Hessian. -/
def covariant (P Q : Plane K) : Plane K :=
  (↑(3:ℕ):Plane K)*(P*pderiv 1 Q) - (↑(2:ℕ):Plane K)*(pderiv 1 P*Q)

theorem covariant_bound (h : Bound (axis 1) P (↑(3:ℕ)))
    (g : Bound (axis 1) Q (↑(2:ℕ))) : Bound (axis 1) (covariant P Q) (↑(3:ℕ)) := by
  have hb : Bound (axis 1) (covariant P Q) (↑(4:ℕ)) := by
    have h₁ : Bound (axis 1) (pderiv 1 P) 2 := h.partial 1
    have h₂ : Bound (axis 1) (pderiv 1 Q) 1 := g.partial 1
    rw [covariant,← map_natCast C,← map_natCast C]
    exact ((h.mul h₂).C_mul _).sub ((h₁.mul g).C_mul _)
  apply hb.drop_slice
  have hz (i : ℕ) (hi : 3 < i) := h.slice_zero (j := i) (by omega)
  have hu (i : ℕ) (hi : 2 < i) := g.slice_zero (j := i) (by omega)
  rw [covariant,slice_sub,slice_nat,slice_nat]
  simp only [slice_mul,Finset.sum_range_succ,Finset.sum_range_zero,slice_dy]
  norm_num [hz,hu]
  ring

theorem covariant_zero (P : Plane K) :
    slice (covariant P (cubic P)) 0 =
      2*(27*slice P 0^2*slice P 3-9*slice P 0*slice P 1*slice P 2+2*slice P 1^3) := by
  rw [covariant,slice_sub,slice_nat,slice_nat]
  simp only [slice_mul,Finset.sum_range_succ,Finset.sum_range_zero,slice_dy]
  simp only [cubic,slice_sub,slice_nat]
  simp only [slice_mul,Finset.sum_range_succ,Finset.sum_range_zero,slice_dy]
  norm_num
  ring

theorem Probe.third [CharZero K] (v : Probe K) (ha : 0 < a)
    (hb : Bound (axis 1) P (↑(3:ℕ))) (h : Deep a (3*a) (v.app P)) :
    Polynomial.X^(3*a) ∣
      27*slice P 0^2*slice P 3-9*slice P 0*slice P 1*slice P 2+2*slice P 1^3 := by
  have h₁ := v.dy (n := 2*a) ha (by rw [show 2*a+a = 3*a by omega]; exact h)
  have h₂ := v.dy (n := a) ha (P := pderiv 1 P) (by rw [show a+a = 2*a by omega]; exact h₁)
  have hh : Deep a (4*a) (v.app (Light.cubic P)) := by
    rw [Light.cubic,map_sub,map_mul,map_mul,map_mul,map_mul]
    apply Deep.sub
    · rw [show 4*a = 3*a+a by omega]
      exact (h.mul h₂).dvd (dvd_mul_left _ _)
    · rw [show 4*a = 2*a+2*a by omega]
      exact (h₁.mul h₁).dvd (dvd_mul_left _ _)
  have h₃ := v.dy (n := 3*a) ha (P := Light.cubic P)
    (by rw [show 3*a+a = 4*a by omega]; exact hh)
  have ht : Deep a (6*a) (v.app (covariant P (Light.cubic P))) := by
    rw [covariant,map_sub,map_mul,map_mul,map_mul,map_mul]
    apply Deep.sub
    · rw [show 6*a = 3*a+3*a by omega]
      exact (h.mul h₃).dvd (dvd_mul_left _ _)
    · rw [show 6*a = 2*a+4*a by omega]
      exact (h₁.mul hh).dvd (dvd_mul_left _ _)
  obtain ⟨T,he⟩ := v.divides ht (covariant_bound hb (cubic_bound hb))
    (by omega : 3*a+a*3 ≤ 6*a)
  have hz := covariant_zero P
  rw [he,slice_x_pow_mul] at hz
  rw [← (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num : (2:K) ≠ 0))).dvd_mul_left,
    map_ofNat,← hz]
  exact dvd_mul_right _ _

open Polynomial in
theorem Probe.reflected_third [CharZero K] (v : Probe K) (ha : 0 < a)
    (hp : Bound (axis 0) P (↑(3:ℕ))) (hq : Bound (axis 1) P m)
    (h : Deep a (3*a) (v.app (reindex (axis 1) m 0 P))) :
    (27*border P^2*coeffX P 3 - 9*border P*coeffX P 1*coeffX P 2 +
      2*coeffX P 1^3).natDegree ≤ m+m+m-3*a := by
  have hh := v.third ha (hp.cross_bound m) h
  rw [hq.cross_slice,hq.cross_slice,hq.cross_slice,hq.cross_slice] at hh
  have h₀ := hq.horizontal_degree 0
  have h₁ := hq.horizontal_degree 1
  have h₂ := hq.horizontal_degree 2
  have h₃ := hq.horizontal_degree 3
  have bound {i j : ℕ} {A B : K[X]} (ha : A.natDegree ≤ i) (hb : B.natDegree ≤ j) :
      (A*B).natDegree ≤ i+j := natDegree_mul_le.trans (Nat.add_le_add ha hb)
  rw [← coeffX_zero,sq,pow_succ,sq,← map_ofNat Polynomial.C (n := 27),
    ← map_ofNat Polynomial.C (n := 9),← map_ofNat Polynomial.C (n := 2),
    mul_assoc (Polynomial.C 27),mul_assoc (Polynomial.C 9),mul_assoc (Polynomial.C 9)]
  apply reflected_bound
  · exact (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans
      (max_le ((natDegree_C_mul_le ..).trans (bound (bound h₀ h₀) h₃))
        ((natDegree_C_mul_le ..).trans (bound (bound h₀ h₁) h₂))))
      ((natDegree_C_mul_le ..).trans (bound (bound h₁ h₁) h₁)))
  rw [reflect_add,reflect_sub,reflect_C_mul,reflect_C_mul,reflect_C_mul,
    reflect_mul _ _ (bound h₀ h₀) h₃,reflect_mul _ _ (bound h₀ h₁) h₂,
    reflect_mul _ _ (bound h₁ h₁) h₁,reflect_mul _ _ h₀ h₀,reflect_mul _ _ h₀ h₁,
    reflect_mul _ _ h₁ h₁,map_ofNat,map_ofNat,map_ofNat]
  convert hh using 1
  ring

end J2.Light
