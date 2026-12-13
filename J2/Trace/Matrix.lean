module

public import J2.Trace.Moment

/-!
# Residue equals the trace of multiplication

Reducing Y times a remainder subtracts a single multiple of the monic
denominator. Taking the diagonal coefficient gives a telescoping sum.
This argument also covers nonreduced fibers.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Trace

variable {K : Type*} [Field K] {U V : Plane K} {m : ℕ}

theorem slice_sum {ι : Type*} (s : Finset ι) (f : ι → Plane K) (j : ℕ) :
    slice (∑ i ∈ s, f i) j = ∑ i ∈ s, slice (f i) j := by
  simp only [slice,stripe,map_sum]

theorem expand (h : Low U m) :
    U = ∑ i ∈ Finset.range m, along (slice U i)*y K^i := by
  apply slice_ext
  intro j
  rw [slice_sum]
  simp only [slice_along_term,Finset.sum_ite_eq',Finset.mem_range]
  split
  · rfl
  · exact h.slice_zero (by omega)

namespace Base

variable (d : Base K)

def matrix (U : Plane K) : Matrix (Fin d.m) (Fin d.m) (Polynomial K) :=
  Matrix.of fun i j => slice (d.rem (U*y K^j.val)) i.val

def diag (U : Plane K) (i : ℕ) := slice (d.rem (U*y K^i)) i

theorem next (U : Plane K) :
    d.rem (y K*U) = y K*d.rem U - along (d.res U)*d.P := by
  apply d.rem_of
  · have hb : Bound (axis 1) (y K*d.rem U) d.m :=
      ((bound_y K _).mul (d.low U)).mono (by rw [axis_self]; omega)
    have ht : Bound (axis 1) (along (d.res U)*d.P) d.m :=
      ((along_bound _).mul d.monic.bound).mono (by omega)
    apply (hb.sub ht).drop_slice
    rw [slice_sub,slice_along_mul,d.monic.top,mul_one,sub_eq_zero,res]
    have hm := d.pos
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ d.m)] using
      slice_y_mul (d.rem U) (d.m-1)
  · rw [sub_sub_eq_add_sub,add_sub_right_comm,← mul_sub]
    exact dvd_add (dvd_mul_of_dvd_right (d.dvd U) _) (dvd_mul_left _ _)

theorem diag_step (U : Plane K) (i : ℕ) :
    d.diag U (i+1) = d.diag U i - slice d.P (i+1)*d.res (U*y K^i) := by
  rw [diag,show U*y K^(i+1) = y K*(U*y K^i) by rw [pow_succ]; ring,d.next,
    slice_sub,slice_y_mul,slice_along_mul,mul_comm (d.res _)]
  rfl

theorem telescope (U : Plane K) (n : ℕ) :
    (∑ i ∈ Finset.range n, d.diag U i) =
      (∑ i ∈ Finset.range n, slice (pderiv 1 d.P) i * d.res (U*y K^i)) +
      n*d.diag U n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,d.diag_step,slice_dy,Nat.cast_succ]
    ring

theorem trace_matrix (U : Plane K) : (d.matrix U).trace = d.tr U := by
  change (∑ i : Fin d.m, d.diag U i.val) = _
  rw [Fin.sum_univ_eq_sum_range (d.diag U),d.telescope]
  have hz : d.diag U d.m = 0 := (d.low _).slice_zero (by omega)
  have hb : Low (pderiv 1 d.P) d.m := d.monic.bound.partial 1
  rw [hz,mul_zero,add_zero,tr]
  conv_rhs => rw [expand hb,Finset.mul_sum,d.res_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm U,d.res_along]

theorem rem_sum {ι : Type*} (s : Finset ι) (f : ι → Plane K) :
    d.rem (∑ i ∈ s, f i) = ∑ i ∈ s, d.rem (f i) := by
  classical
  apply d.rem_of
  · induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact bound_zero _ _
    | @insert i s h ih =>
      rw [Finset.sum_insert h]
      exact (d.low _).add ih
  · rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun i _ => d.dvd _)

theorem rem_along (a : Polynomial K) (U : Plane K) :
    d.rem (along a*U) = along a*d.rem U := by
  apply d.rem_of (((along_bound a).mul (d.low U)).mono (by omega))
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right (d.dvd U) _

theorem rem_mul (U V : Plane K) : d.rem (U*V) = d.rem (U*d.rem V) := by
  apply d.rem_of (d.low _)
  rw [← sub_add_sub_cancel (U*V) (U*d.rem V),← mul_sub]
  exact dvd_add (dvd_mul_of_dvd_right (d.dvd V) _) (d.dvd _)

theorem matrix_mul (U V : Plane K) : d.matrix (U*V) = d.matrix U*d.matrix V := by
  ext i j : 1
  rw [Matrix.mul_apply]
  change slice (d.rem (U*V*y K^j.val)) i.val =
    ∑ k : Fin d.m, slice (d.rem (U*y K^k.val)) i.val * slice (d.rem (V*y K^j.val)) k.val
  rw [mul_assoc,d.rem_mul,Fin.sum_univ_eq_sum_range (fun k =>
    slice (d.rem (U*y K^k)) i.val * slice (d.rem (V*y K^j.val)) k)]
  conv_lhs => rw [expand (d.low (V*y K^j.val)),Finset.mul_sum,d.rem_sum,slice_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm U,d.rem_along,slice_along_mul,mul_comm]

theorem matrix_one : d.matrix 1 = 1 := by
  ext i j : 1
  rw [Matrix.one_apply]
  change slice (d.rem (1*y K^j.val)) i.val = _
  have h : Low (y K^j.val) d.m := (bound_y_pow _ _).mono (by omega)
  rw [one_mul,d.rem_of (U := y K^j.val) h (by rw [sub_self]; exact dvd_zero _),slice_y_pow]
  simp [Fin.ext_iff,eq_comm]

theorem matrix_pow (Q : Plane K) (j : ℕ) : d.matrix (Q^j) = d.matrix Q^j := by
  induction j with
  | zero => rw [pow_zero,pow_zero,d.matrix_one]
  | succ j ih => rw [pow_succ,pow_succ,d.matrix_mul,ih]

theorem trace_power (Q : Plane K) (j : ℕ) :
    (d.matrix Q^j).trace = d.moment Q j := by
  rw [← d.matrix_pow,d.trace_matrix,moment]

end Base
end J2.Trace
