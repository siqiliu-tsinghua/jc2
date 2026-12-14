module

public import J2.Moment.Residue
public import J2.Quintic.Shift

/-! # The proper numerator of a cleared vertical quotient -/

@[expose] public section
noncomputable section
namespace J2.Moment
open MvPolynomial

variable {K : Type*} [Field K] {P Q Z R L H : Plane K} {N i j k m : ℕ}

theorem proper (hp : MonicY P m) (hm : 0 < m) (hh : MonicY H (k+1))
    (hq : Quiet P (H*Q) m N) (hz : x K^N ∣ H*Q-P*Z) (hr : Low R m) (he : Q = P*L+R)
    (hi : i < N) :
    ∃ U : Polynomial K, U.natDegree ≤ k ∧ U.coeff k = entry R i (m-1) ∧
      U = coeffX (Z-H*L) i := by
  have hb : Bound (axis 1) (H*R) (↑(m+k:ℕ)) := (hh.bound.mul hr).mono (by omega)
  obtain ⟨U,hu,hU⟩ := hp.divide hm hb
  have hu' : Bound (axis 1) U k := hu.mono (by omega)
  have hpow : x K^N ∣ H*R-P*U := by
    apply x_pow_dvd
    intro t ht
    by_contra! hl
    have hh := hU _ ht
    rw [wt_axis] at hh
    have hd := hq.all hp hU
      (show H*R-P*U = 1*(H*Q)-P*(U+H*L) by rw [he]; ring)
      (by omega : t 1 < m)
    have hv := Polynomial.X_pow_dvd_iff.mp hd (t 0) hl
    rw [slice_coeff,entry,idx_eta] at hv
    exact mem_support_iff.mp ht hv
  have hs := hU.slice_zero (show (m:ℤ)-1 < ↑(m+k:ℕ) by omega)
  rw [slice_sub,hp.bound.slice_mul hu',hp.top,one_mul,sub_eq_zero] at hs
  have hcon : x K^N ∣ Z-(U+H*L) := by
    apply x_pow_cancel hp.border_ne
    convert dvd_sub hpow hz using 1
    rw [he]; ring
  have hr' : Bound (axis 1) R (↑(m-1:ℕ)) := hr.mono (by omega)
  rw [show m+k = k+1+(m-1) by omega,hh.bound.slice_mul hr',hh.top,one_mul] at hs
  refine ⟨coeffX U i,?_,?_,?_⟩
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeffX_coeff,← slice_coeff,hu'.slice_zero (by omega : (k:ℤ) < j),
      Polynomial.coeff_zero]
  · rw [coeffX_coeff,← slice_coeff,← hs,slice_coeff]
  rw [coeffX_sub,coeffX_eq hcon hi,coeffX_add,add_sub_cancel_right]

end J2.Moment
