module

public import J2.Moment.Tilt
public import J2.Moment.Reflection

/-! # Row reflection and degree drop at the sloping upper edge -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Polynomial

variable {K : Type*} [Field K] {P : Plane K} {i m l M a d : ℕ} {p : Polynomial K}

theorem Trapezoid.degree (h : Trapezoid P l m M) (i : ℕ) :
    (coeffX P i).natDegree ≤ M+l*i := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hn
  have hh := h.right _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,mul_neg,mul_comm (↑i:ℤ),← Nat.cast_mul] at hh
  omega

theorem tilt_diagonal (P : Plane K) (l m M : ℕ) :
    Bound (dir 1 l) (tilt l m M P) (↑(M+l*m:ℕ)) := by
  intro t ht
  obtain ⟨w,hw,rfl⟩ := reindex_hit (P := reindex (axis 0) m 1 P) ht
  have hw₀ : w 0 ≤ m := by
    obtain ⟨q,_,rfl⟩ := reindex_hit hw
    rw [idx_left,wt_axis,Int.toNat_sub',Int.toNat_natCast]
    omega
  have hh := Nat.mul_le_mul_left l hw₀
  rw [wt_dir,idx_left,idx_right,wt_dir,mul_one,mul_one,mul_comm (↑(w 0):ℤ),← Nat.cast_mul]
  omega

theorem tilt_width (P : Plane K) (l m M : ℕ) :
    Bound (axis 0) (tilt l m M P) (↑(M+l*m:ℕ)) := by
  intro t ht
  have hh := tilt_diagonal P l m M _ ht
  rw [wt_dir,mul_one] at hh
  rw [wt_axis]
  exact (le_add_of_nonneg_right (by positivity)).trans hh

theorem Trapezoid.reflection (h : Trapezoid P l m M) (hi : i ≤ m) :
    slice (tilt l m M P) (m-i) = reflect (M+l*i) (coeffX P i) := by
  ext j
  rw [slice_coeff,coeff_reflect,coeffX_coeff]
  rcases le_or_gt j (M+l*i) with hj|hj
  · rw [revAt_le hj,h.read (Nat.add_sub_of_le hi) (Nat.sub_add_cancel hj)]
  conv_rhs => rw [revAt_eq_self_of_lt hj,← coeffX_coeff,coeff_eq_zero_of_natDegree_lt ((h.degree _).trans_lt hj)]
  by_contra hn
  have hh := tilt_diagonal P l m M _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right,mul_one,mul_comm (↑(m-i:ℕ):ℤ),← Nat.cast_mul,Nat.mul_sub] at hh
  omega

theorem Trapezoid.drop (h : Trapezoid P l m M) (hi : i ≤ m)
    (hd : X^d ∣ slice (tilt l m M P) (m-i)) : (coeffX P i).natDegree ≤ M+l*i-d := by
  rw [h.reflection hi] at hd
  exact reflected_bound (h.degree _) hd

theorem Trapezoid.variance (h : Trapezoid P l m M) (hm : 2 ≤ m)
    (hd : Light.Deep a (m*a) (translateY p (tilt l m M P))) :
    (2*(m:Polynomial K)*border P*coeffX P 2-
      ((m:Polynomial K)-1)*(coeffX P 1)^2).natDegree ≤ M+M+2*l-2*a := by
  have ht := (Light.variance (r := m) (a := a) (p := p) (tilt_height l m M P) hm hd).2
  rw [h.reflection (by omega : 1 ≤ m),h.reflection hm] at ht
  have h₀ : slice (tilt l m M P) m = reflect M (coeffX P 0) := by
    simpa using h.reflection (Nat.zero_le m)
  have hA : (coeffX P 0).natDegree ≤ M := by simpa using h.degree 0
  have hc : (2:Polynomial K)*m = C (2*(m:K)) := by rw [map_mul,map_ofNat,map_natCast]
  have he : (m:Polynomial K)-1 = C ((m:K)-1) := by rw [map_sub,map_one,map_natCast]
  rw [h₀] at ht
  rw [← coeffX_zero P,hc,he,mul_assoc (C (2*(m:K))),sq]
  apply reflected_bound (m := M+M+2*l) (n := 2*a)
  · apply (natDegree_sub_le ..).trans
    apply max_le
    · exact (natDegree_C_mul_le ..).trans ((natDegree_mul_le.trans
        (Nat.add_le_add hA (h.degree 2))).trans (by omega))
    exact (natDegree_C_mul_le ..).trans ((natDegree_mul_le.trans
      (Nat.add_le_add (h.degree 1) (h.degree 1))).trans (by omega))
  rw [reflect_sub,reflect_C_mul,reflect_C_mul,show M+M+2*l = M+(M+l*2) by omega,
    reflect_mul _ _ hA (h.degree 2),show M+(M+l*2) = M+l*1+(M+l*1) by omega,
    reflect_mul _ _ (h.degree 1) (h.degree 1),← hc,← he,← mul_assoc (2*(m:Polynomial K)),← sq]
  exact ht

end J2.Moment
