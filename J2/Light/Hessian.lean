module

public import J2.Light.Reflect

/-! # A degree bound from the Hessian at a center of multiplicity at least three -/

@[expose] public section
noncomputable section
namespace J2.Light
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {m n a : ℕ}

theorem next_slice (hp : Bound (axis 1) P (↑(m+1:ℕ))) (hq : Bound (axis 1) Q (↑(n+1:ℕ))) :
    slice (P*Q) (m+n+1) =
      slice P m*slice Q (n+1) + slice P (m+1)*slice Q n := by
  rw [slice_mul,← Finset.sum_subset (s₁ := ({m,m+1} : Finset ℕ)) (by
    intro i hi
    simp at hi
    rw [Finset.mem_range]
    omega) (by
    intro i _ hi
    simp at hi
    rcases lt_or_ge i m with h|h
    · rw [hq.slice_zero (by omega),mul_zero]
    rw [hp.slice_zero (by omega),zero_mul])]
  simp [show m+n+1-m = n+1 by omega,show m+n+1-(m+1) = n by omega]

/-- Binary Hessian up to a scalar. The two highest rows vanish identically. -/
def hessian (n : ℕ) (P : Plane K) : Plane K :=
  ((n+3:ℕ):Plane K)*(P*pderiv 1 (pderiv 1 P))-
    ((n+2:ℕ):Plane K)*(pderiv 1 P*pderiv 1 P)

theorem hessian_bound (h : Bound (axis 1) P (↑(n+3:ℕ))) :
    Bound (axis 1) (hessian n P) (↑(2*n+2:ℕ)) := by
  have h₁ : Bound (axis 1) (pderiv 1 P) (↑(n+2:ℕ)) :=
    (h.partial 1).mono (by rw [axis_self]; omega)
  have h₂ : Bound (axis 1) (pderiv 1 (pderiv 1 P)) (↑(n+1:ℕ)) :=
    (h₁.partial 1).mono (by rw [axis_self]; omega)
  have ht : Bound (axis 1) (hessian n P) (↑(2*n+4:ℕ)) := by
    rw [hessian,← map_natCast C,← map_natCast C]
    exact (((h.mul h₂).C_mul _).mono (by omega)).sub (((h₁.mul h₁).C_mul _).mono (by omega))
  apply horizontal_bound
  intro i hi
  by_cases hl : 2*n+4 < i
  · exact ht.slice_zero (by omega)
  rw [hessian,slice_sub,slice_nat,slice_nat]
  rcases (show i = 2*n+4 ∨ i = 2*n+3 by omega) with rfl|rfl
  · rw [show 2*n+4 = n+3+(n+1) by omega,h.slice_mul h₂,
      show n+3+(n+1) = n+2+(n+2) by omega,h₁.slice_mul h₁]
    simp only [slice_dy]
    push_cast
    ring
  rw [show 2*n+3 = n+2+n+1 by omega,next_slice h h₂,
    show n+2+n+1 = n+1+(n+1)+1 by omega,next_slice h₁ h₁]
  simp only [slice_dy]
  push_cast
  ring

theorem hessian_zero (P : Plane K) (n : ℕ) :
    slice (hessian n P) 0 =
      2*((n:Polynomial K)+3)*slice P 0*slice P 2-((n:Polynomial K)+2)*slice P 1^2 := by
  rw [hessian,slice_sub,slice_nat,slice_nat]
  simp only [slice_mul,Finset.sum_range_succ,Finset.sum_range_zero,slice_dy]
  push_cast
  ring

theorem Probe.hessian (v : Probe K) (ha : 0 < a)
    (hb : Bound (axis 1) P (↑(n+3:ℕ))) (h : Deep a ((n+3)*a) (v.app P)) :
    Polynomial.X^(2*a) ∣
      2*((n:Polynomial K)+3)*slice P 0*slice P 2-((n:Polynomial K)+2)*slice P 1^2 := by
  have h₁ := v.dy (n := (n+2)*a) ha (by rw [show (n+2)*a+a = (n+3)*a by ring]; exact h)
  have h₂ := v.dy (n := (n+1)*a) ha (P := pderiv 1 P)
    (by rw [show (n+1)*a+a = (n+2)*a by ring]; exact h₁)
  have hh : Deep a ((2*n+4)*a) (v.app (Light.hessian n P)) := by
    rw [Light.hessian,map_sub,map_mul,map_mul,map_mul,map_mul]
    apply Deep.sub
    · rw [show (2*n+4)*a = (n+3)*a+(n+1)*a by ring]
      exact (h.mul h₂).dvd (dvd_mul_left _ _)
    · rw [show (2*n+4)*a = (n+2)*a+(n+2)*a by ring]
      exact (h₁.mul h₁).dvd (dvd_mul_left _ _)
  obtain ⟨T,ht⟩ := v.divides hh (hessian_bound hb)
    (by apply le_of_eq; ring : 2*a+a*(2*n+2) ≤ (2*n+4)*a)
  rw [← hessian_zero,ht,slice_x_pow_mul]
  exact dvd_mul_right _ _

open Polynomial in
theorem Probe.reflected_hessian (v : Probe K) (ha : 0 < a)
    (hp : Bound (axis 0) P (↑(n+3:ℕ))) (hq : Bound (axis 1) P m)
    (h : Deep a ((n+3)*a) (v.app (reindex (axis 1) m 0 P))) :
    (2*((n:K[X])+3)*border P*coeffX P 2-((n:K[X])+2)*coeffX P 1^2).natDegree ≤ m+m-2*a := by
  have hh := v.hessian ha (hp.cross_bound m) h
  rw [hq.cross_slice,hq.cross_slice,hq.cross_slice] at hh
  have hz := hq.horizontal_degree 0
  have hu := hq.horizontal_degree 1
  have ht := hq.horizontal_degree 2
  have h₁ : 2*((n:K[X])+3) = Polynomial.C (2*((n:K)+3)) := by simp [map_ofNat]
  have h₂ : (n:K[X])+2 = Polynomial.C ((n:K)+2) := by simp [map_ofNat]
  rw [← coeffX_zero,h₁,h₂,mul_assoc,sq]
  apply reflected_bound
  · exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans
      (natDegree_mul_le.trans (Nat.add_le_add hz ht))) ((natDegree_C_mul_le ..).trans
      (natDegree_mul_le.trans (Nat.add_le_add hu hu))))
  rw [reflect_sub,reflect_C_mul,reflect_C_mul,reflect_mul _ _ hz ht,reflect_mul _ _ hu hu,
    ← h₁,← h₂,← mul_assoc,← sq]
  exact hh

end J2.Light
