module

public import J2.TwentyFour396.Scale
public import J2.Coefficients.Horizontal
import J2.Coefficients.Cone

/-! # Reading coefficients after dilation -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial

variable {K : Type*} [Field K] {P : Plane K} {r i j n : ℕ} {w A : ℤ}

theorem cross_entry (hp : Bound (dir w (-1)) P A) (he : A-j*w+i = (n:ℤ)) :
    J2.entry (reindex (dir w (-1)) A 0 P) n j = J2.entry P j i := by
  rw [J2.entry,J2.entry]
  conv_lhs => rw [P.as_sum,map_sum,MvPolynomial.coeff_sum]
  conv_rhs => rw [P.as_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hh := hp d hd
  rw [wt_dir] at hh
  rw [reindex_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial,wt_dir]
  have h' : idx (A-((d 0:ℤ)*w+d 1*(-1))).toNat (d 0) = idx n j ↔ d = idx j i := by
    rw [idx_eq_iff]
    constructor
    · rintro ⟨h₁,rfl⟩
      exact exp_ext (by simp) (by rw [idx_right]; omega)
    · rintro rfl
      simp only [idx_left,idx_right,and_true]
      omega
  simp only [h']

theorem scaled_bound (hp : Bound heavy P (-(7*(r:ℤ)))) :
    Bound (dir (-1) 3) (scaled r P) (7*(r:ℤ)) := by
  intro d hd
  obtain ⟨v,hv,rfl⟩ := reindex_hit hd
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (hp _ hv)),heavy,wt_dir]
  omega

theorem scaled_degree (hp : Bound heavy P (-(7*(r:ℤ)))) (n : ℕ) :
    (coeffX (scaled r P) n).natDegree ≤ (7*r+n)/3 :=
  (scaled_bound hp).coeffX_le (by decide) (by omega)

theorem scaled_entry (hp : Bound heavy P (-(7*(r:ℤ)))) (he : i+3*j = 7*r+n) :
    (coeffX (scaled r P) n).coeff j = (coeffX P j).coeff i := by
  rw [coeffX_coeff,coeffX_coeff]
  exact cross_entry hp (by omega)

theorem scaled_slice (hp : Bound heavy P (-(7*(r:ℤ)))) (j : ℕ) :
    X^(7*r)*slice (scaled r P) j = X^(3*j)*coeffX P j := by
  ext n
  rw [coeff_X_pow_mul',coeff_X_pow_mul']
  split <;> split
  · rw [slice_coeff,← coeffX_coeff]
    exact scaled_entry hp (by omega)
  · rw [slice_coeff,← coeffX_coeff]
    exact coeff_eq_zero_of_natDegree_lt ((scaled_degree hp _).trans_lt (by omega))
  · symm
    rw [coeffX_coeff]
    by_contra hn
    have ht := hp _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [heavy,wt_dir,idx_left,idx_right] at ht
    omega
  · rfl

theorem scaled_border {g : K[X]} (hp : Bound heavy P (-(7*(r:ℤ))))
    (ht : border P = X^(7*r)*g) (n : ℕ) :
    (coeffX (scaled r P) n).coeff 0 = g.coeff n := by
  rw [scaled_entry hp (i := n+7*r) (by omega),coeffX_zero,ht,coeff_X_pow_mul]

end J2.TwentyFour396
