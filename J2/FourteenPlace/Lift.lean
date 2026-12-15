module

public import J2.Fourteen.Back
public import J2.Moment.Paired

/-! # The first two rows of the reversed angle -/

@[expose] public section
noncomputable section
namespace J2.FourteenPlace
open Polynomial Residue Fourteen

variable {K : Type*} [Field K] {P Q H Z : Plane K}
    {f g A B W R S : K[X]} {v c J z : K} {i j k n : ℕ}

def lift (k : ℕ) : Plane K →ₗ[K] Plane K := reindex (inward 1 5) (-(k:ℤ)) 0

open MvPolynomial in
theorem lift_entry (hp : Bound (inward 1 5) P (-(k:ℤ))) {u : ℕ}
    (he : 5*i+j = k+u) : entry (lift k P) u i = entry P i j := by
  rw [entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,MvPolynomial.coeff_sum]
  conv_rhs => rw [P.as_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := hp d hd
  rw [wt_inward] at hh
  rw [lift,reindex_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial,wt_inward]
  have ht : idx (-↑k - -(5*(d 0:ℤ)+1*(d 1:ℤ))).toNat (d 0) = idx u i ↔ d = idx i j := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨h₁,rfl⟩
      exact exp_ext (by simp) (by rw [idx_right]; omega)
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      omega
  simp only [ht]

theorem lift_frame (h : Frame n P) :
    coeffX (lift (14*n) P) i = reflect (3*n) (coeffX (angular n P) i) := by
  ext j
  rw [coeff_reflect,coeffX_coeff,coeffX_coeff]
  by_cases hj : j ≤ 3*n
  · rw [revAt_le hj]
    rw [P.as_sum,map_sum,map_sum,entry,entry,MvPolynomial.coeff_sum,MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have h₁ := h.box.left _ hd
    have h₂ := h.box.right _ hd
    have h₃ := h.low _ hd
    rw [wt_axis] at h₁ h₂
    rw [wt_inward] at h₃
    rw [lift,reindex_monomial,angular_monomial _ _ _ (by omega) (by omega),
      MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial,wt_inward]
    simp only [idx_eq_iff]
    split_ifs <;> first | rfl | exfalso; omega
  rw [revAt_eq_self_of_lt (by omega)]
  have he : entry (lift (14*n) P) i j = 0 := by
    by_contra hne
    rw [entry,lift] at hne
    obtain ⟨d,hd,heq⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hne)
    have := h.box.left _ hd
    rw [wt_axis] at this
    rw [idx_eq_iff] at heq
    omega
  rw [he,← coeffX_coeff]
  exact (coeff_eq_zero_of_natDegree_lt ((h.vertical.horizontal_degree _).trans_lt (by omega))).symm

theorem low_lift (hd : x K^6 ∣ Q) : X^6 ∣ coeffX (lift k Q) i := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeffX_coeff]
  by_contra hne
  rw [entry,lift] at hne
  obtain ⟨d,hd',heq⟩ := reindex_hit (MvPolynomial.mem_support_iff.mpr hne)
  rw [idx_eq_iff] at heq
  have := x_dvd_entry hd (by omega : d 0 < 6) (d 1)
  rw [entry,idx_eta] at this
  exact MvPolynomial.mem_support_iff.mp hd' this

end J2.FourteenPlace
