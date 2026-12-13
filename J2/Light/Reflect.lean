module

public import J2.Light.Cubic

/-! # Reflecting the Hessian constraint into a degree bound -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

variable {K : Type*} [Field K] {P : Plane K} {a m n : ℕ}

theorem Bound.cross_slice (h : Bound (axis 1) P m) (j : ℕ) :
    slice (reindex (axis 1) m 0 P) j = reflect m (coeffX P j) := by
  ext k
  rw [slice_coeff,coeff_reflect,coeffX_coeff,entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,MvPolynomial.coeff_sum]
  conv_rhs => rw [P.as_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := h d hd
  rw [wt_axis] at hh
  rw [reindex_monomial,wt_axis,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
  have he : idx (↑m-↑(d 1):ℤ).toNat (d 0) = idx k j ↔ d = idx j (revAt m k) := by
    rw [idx_eq_iff]
    rcases le_or_gt k m with hk|hk
    · rw [revAt_le hk]
      constructor
      · rintro ⟨h₁,rfl⟩
        exact exp_ext (by simp) (by rw [idx_right]; omega)
      · rintro rfl
        simp only [idx_left,idx_right,and_true]
        omega
    · rw [revAt_eq_self_of_lt hk]
      constructor
      · intro h; omega
      · rintro rfl; rw [idx_right] at hh; omega
  simp only [he]

theorem Bound.cross_bound (h : Bound (axis 0) P n) (m : ℕ) :
    Bound (axis 1) (reindex (axis 1) m 0 P) n := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  rw [wt_axis,idx_right,← wt_axis]
  exact h _ hv

theorem reflected_bound {p : Polynomial K} (hp : p.natDegree ≤ m)
    (hd : X^n ∣ reflect m p) : p.natDegree ≤ m-n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rcases le_or_gt i m with hl|hl
  · have hh := X_pow_dvd_iff.mp hd (m-i) (by omega)
    rwa [coeff_reflect,revAt_le (by omega),Nat.sub_sub_self hl] at hh
  exact coeff_eq_zero_of_natDegree_lt (hp.trans_lt hl)

theorem Light.Probe.reflected_cubic [CharZero K] (v : Light.Probe K) (ha : 0 < a)
    (hp : Bound (axis 0) P (↑(3:ℕ))) (hq : Bound (axis 1) P m)
    (h : Light.Deep a (3*a) (v.app (reindex (axis 1) m 0 P))) :
    (3*border P*coeffX P 2-coeffX P 1^2).natDegree ≤ m+m-2*a := by
  have hh := v.cubic ha (hp.cross_bound m) h
  rw [hq.cross_slice,hq.cross_slice,hq.cross_slice] at hh
  have hz := hq.horizontal_degree 0
  have hu := hq.horizontal_degree 1
  have ht := hq.horizontal_degree 2
  rw [← coeffX_zero,mul_assoc,sq,← map_ofNat C (n := 3)]
  apply reflected_bound
  · exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans
      (natDegree_mul_le.trans (Nat.add_le_add hz ht))) (natDegree_mul_le.trans (Nat.add_le_add hu hu)))
  rw [reflect_sub,reflect_C_mul,reflect_mul _ _ hz ht,reflect_mul _ _ hu hu,map_ofNat,
    ← mul_assoc,← sq]
  exact hh

end J2
