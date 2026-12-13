module

public import J2.Discriminant.Turn
public import J2.Light.Reflect

/-! # A discriminant bound from a double root at infinity -/

@[expose] public section
noncomputable section
namespace J2.Discriminant
open Residue OneFortyFour TwoRoots

variable {K : Type*} [Field K] {P Q F G U V H : Plane K} {z a b α β J : K}
  {r s n m i j d e k l q : ℕ}

open MvPolynomial Light Moment

def det (P : Plane K) :=
  (↑(2:ℕ):Plane K)*(P*pderiv 1 (pderiv 1 P)) - pderiv 1 P * pderiv 1 P

theorem det_bound (h : Bound (axis 1) P (↑(2:ℕ))) :
    Bound (axis 1) (det P) (↑(0:ℕ)) := by
  have ht : Bound (axis 1) (det P) 2 := by
    have h₁ : Bound (axis 1) (pderiv 1 P) 1 := h.partial 1
    have h₂ : Bound (axis 1) (pderiv 1 (pderiv 1 P)) 0 := h₁.partial 1
    rw [det,← map_natCast C]
    exact ((h.mul h₂).C_mul _).sub (h₁.mul h₁)
  have hz (i : ℕ) (hi : 2 < i) := h.slice_zero (j := i) (by omega)
  apply horizontal_bound
  intro i hi
  by_cases hl : 2 < i
  · exact ht.slice_zero (by omega)
  have he : i = 1 ∨ i = 2 := by omega
  rw [det,slice_sub,slice_nat]
  rcases he with rfl | rfl <;>
    simp only [slice_mul,Finset.sum_range_succ,Finset.sum_range_zero,
      slice_dy] <;> norm_num [hz] <;> ring

theorem det_zero (P : Plane K) :
    slice (det P) 0 = 4*slice P 0*slice P 2-slice P 1^2 := by
  rw [det,slice_sub,slice_nat]
  simp only [slice_mul,Finset.sum_range_succ,Finset.sum_range_zero,slice_dy]
  push_cast
  ring

theorem determinant (v : Probe K) (ha : 0 < n) (hb : Bound (axis 1) P (↑(2:ℕ)))
    (h : Deep n (2*n) (v.app P)) :
    Polynomial.X^(2*n) ∣ 4*slice P 0*slice P 2-slice P 1^2 := by
  have h₁ := v.dy (n := n) ha (by rw [show n+n = 2*n by omega]; exact h)
  have hh : Deep n (2*n) (v.app (det P)) := by
    rw [det,map_sub,map_mul,map_mul,map_mul]
    apply Deep.sub
    · exact (h.dvd (dvd_mul_right _ _)).dvd (dvd_mul_left _ _)
    · rw [two_mul]
      exact h₁.mul h₁
  obtain ⟨T,ht⟩ := v.divides hh (det_bound hb) (by omega : 2*n+n*0 ≤ 2*n)
  rw [← det_zero,ht,slice_x_pow_mul]
  exact dvd_mul_right _ _

open Polynomial in
theorem reflected (hp : Box P m n) (h : i+j=m) :
    slice (Moment.turn m n P) j = Polynomial.reflect n (coeffX P i) := by
  ext k
  rw [slice_coeff,coeff_reflect]
  rcases le_or_gt k n with hk|hk
  · rw [revAt_le hk,coeffX_coeff]
    exact hp.read h (Nat.sub_add_cancel hk)
  rw [revAt_eq_self_of_lt hk,coeff_eq_zero_of_natDegree_lt
    ((hp.right.horizontal_degree i).trans_lt hk),← coeffX_coeff,
    (turn_bound m n P).left.coeffX_zero (by omega),coeff_zero]

open Polynomial in
theorem degree_bound (v : Probe K) (ha : 0 < k) (hp : Box P 2 n)
    (h : Deep k (2*k) (v.app (Moment.turn 2 n P))) :
    (4*border P*coeffX P 2-coeffX P 1^2).natDegree ≤ n+n-2*k := by
  have hh := determinant v ha (turn_bound 2 n P).right h
  rw [reflected hp (by decide : 2+0=2),reflected hp (by decide : 0+2=2),
    reflected hp (by decide : 1+1=2)] at hh
  have hz := hp.right.horizontal_degree 0
  have hu := hp.right.horizontal_degree 1
  have ht := hp.right.horizontal_degree 2
  rw [← coeffX_zero,mul_assoc,sq,← map_ofNat Polynomial.C (n := 4)]
  apply reflected_bound
  · exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans
      (natDegree_mul_le.trans (Nat.add_le_add hz ht))) (natDegree_mul_le.trans (Nat.add_le_add hu hu)))
  rw [reflect_sub,reflect_C_mul,reflect_mul _ _ hz ht,reflect_mul _ _ hu hu,map_ofNat,
    ← mul_assoc,← sq,mul_right_comm 4]
  exact hh

theorem Rows.discriminant [CharZero K] [IsAlgClosed K] {u L c : K} (h : Rows P Q J u L a c) :
    (4*border P*coeffX P 2-coeffX P 1^2).natDegree ≤ 8 := by
  obtain ⟨p,hp⟩ := h.deep
  let v : Probe K := ⟨1,y K+along p,by simp,by simp [border_along]⟩
  exact degree_bound v (by decide : 0 < 4) h.small (by simpa [v,Probe.app] using hp)

end J2.Discriminant
