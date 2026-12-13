module

public import J2.Moment.Bound

/-! # Recovering an original vertical residue from a cleared quotient -/

@[expose] public section
noncomputable section
namespace J2.Moment
open MvPolynomial

variable {K : Type*} [Field K] {P Q Z R L : Plane K} {N i j k m : ℕ}

theorem slice_y (Q : Plane K) (j k : ℕ) : slice (y K^j*Q) (k+j) = slice Q k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,← add_assoc,slice_y_mul,ih]

theorem compare (hp : MonicY P m) (hm : 0 < m) (hq : Quiet P (y K^(k+1)*Q) m N)
    (hz : x K^N ∣ y K^(k+1)*Q-P*Z) (hr : Low R m) (he : Q = P*L+R)
    (hi : i < N) : entry Z i k = entry R i (m-1) := by
  have hb : Bound (axis 1) (y K^(k+1)*R) (↑(m+k:ℕ)) :=
    ((bound_y_pow _ _).mul hr).mono (by omega)
  obtain ⟨U,hu,hU⟩ := hp.divide hm hb
  have hu' : Bound (axis 1) U k := hu.mono (by omega)
  have hpow : x K^N ∣ y K^(k+1)*R-P*U := by
    apply x_pow_dvd
    intro t ht
    by_contra! hl
    have hh := hU _ ht
    rw [wt_axis] at hh
    have hd := hq.all hp hU
      (show y K^(k+1)*R-P*U = 1*(y K^(k+1)*Q)-P*(U+y K^(k+1)*L) by rw [he]; ring)
      (by omega : t 1 < m)
    have hv := Polynomial.X_pow_dvd_iff.mp hd (t 0) hl
    rw [slice_coeff,entry,idx_eta] at hv
    exact mem_support_iff.mp ht hv
  have hs := hU.slice_zero (show (m:ℤ)-1 < ↑(m+k:ℕ) by omega)
  rw [slice_sub,hp.bound.slice_mul hu',hp.top,one_mul,sub_eq_zero] at hs
  have hh : x K^N ∣ Z-(U+y K^(k+1)*L) := by
    apply x_pow_cancel hp.border_ne
    convert dvd_sub hpow hz using 1
    rw [he]; ring
  have hy : slice (y K^(k+1)*L) k = 0 := by
    rw [slice_mul]
    exact Finset.sum_eq_zero fun r hr => by
      rw [slice_y_pow,ite_eq_right (by have := Finset.mem_range.mp hr; omega),zero_mul]
  rw [← coeffX_coeff,coeffX_eq hh hi,coeffX_coeff,← slice_coeff,slice_add,hy,add_zero,← hs,
    show m+k = m-1+(k+1) by omega,slice_y,slice_coeff]

end J2.Moment
