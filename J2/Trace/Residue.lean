module

public import J2.Residue.Basic

/-! # Residues in the finite monic algebra K[X,Y]/(P)

Only remainders of degree below m in Y are used. The residue is the
coefficient of Y^(m-1) in the remainder, i.e. [Y^(-1)] Q/P.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Trace

structure Base (K : Type*) [Field K] where
  P : Plane K
  m : ℕ
  pos : 0 < m
  monic : MonicY P m

namespace Base

variable {K : Type*} [Field K] (d : Base K) {U V R S : Plane K}

theorem top : Top (axis 1) d.P d.m := by
  refine ⟨d.monic.bound,?_⟩
  intro he
  have h := d.monic.top
  rw [slice,stripe,he,map_zero] at h
  exact zero_ne_one h

theorem exists_quot (U : Plane K) : ∃ Q : Plane K, Low (U-d.P*Q) d.m := by
  have hb : Bound (axis 1) U U.totalDegree := by
    intro i hi
    have := degree_mem hi
    rw [degree_pair] at this
    rw [wt_axis]; omega
  obtain ⟨Q,_,hq⟩ := d.monic.divide d.pos hb
  exact ⟨Q,hq⟩

def quot (U : Plane K) := (d.exists_quot U).choose
def rem (U : Plane K) := U-d.P*d.quot U
def res (U : Plane K) := slice (d.rem U) (d.m-1)
def tr (U : Plane K) := d.res (U*pderiv 1 d.P)
def moment (Q : Plane K) (j : ℕ) := d.tr (Q^j)

theorem low (U : Plane K) : Low (d.rem U) d.m := (d.exists_quot U).choose_spec

theorem eqn (U : Plane K) : U = d.P*d.quot U+d.rem U := by rw [rem]; ring

theorem dvd (U : Plane K) : d.P ∣ U-d.rem U := ⟨d.quot U,by rw [rem]; ring⟩

theorem low_unique (hr : Low R d.m) (hd : d.P ∣ R) : R = 0 := by
  obtain ⟨V,rfl⟩ := hd
  by_cases hv : V = 0
  · rw [hv,mul_zero]
  obtain ⟨a,ht⟩ := top_exists (axis 1) hv
  have hl := (d.top.mul ht).le hr
  obtain ⟨i,_,he⟩ := ht.realized
  rw [wt_axis] at he
  omega

theorem rem_of (hr : Low R d.m) (hd : d.P ∣ U-R) : d.rem U = R := by
  apply sub_eq_zero.mp
  apply d.low_unique ((d.low U).sub hr)
  simpa only [sub_sub_sub_cancel_left] using dvd_sub hd (d.dvd U)

theorem res_of (hr : Low R d.m) (hd : d.P ∣ U-R) : d.res U = slice R (d.m-1) := by
  rw [res,d.rem_of hr hd]

theorem res_low (hr : Low R d.m) : d.res R = slice R (d.m-1) :=
  d.res_of hr (by rw [sub_self]; exact dvd_zero _)

theorem res_zero (hd : d.P ∣ U) : d.res U = 0 := by
  rw [d.res_of (R := 0) (bound_zero _ _) (by simpa using hd),slice_zero]

theorem res_dvd (hd : d.P ∣ U-V) : d.res U = d.res V := by
  rw [d.res_of (d.low V) (by simpa only [sub_add_sub_cancel] using dvd_add hd (d.dvd V))]
  rfl

theorem res_add (U V : Plane K) : d.res (U+V) = d.res U+d.res V := by
  rw [d.res_of ((d.low U).add (d.low V)) (by
    rw [add_sub_add_comm]; exact dvd_add (d.dvd U) (d.dvd V)),slice_add]
  rfl

theorem res_sub (U V : Plane K) : d.res (U-V) = d.res U-d.res V := by
  rw [d.res_of ((d.low U).sub (d.low V)) (by
    rw [sub_sub_sub_comm]; exact dvd_sub (d.dvd U) (d.dvd V)),slice_sub]
  rfl

theorem res_along (a : Polynomial K) (U : Plane K) :
    d.res (along a*U) = a*d.res U := by
  rw [d.res_of (((along_bound a).mul (d.low U)).mono (by omega))
    (by rw [← mul_sub]; exact dvd_mul_of_dvd_right (d.dvd U) _),slice_along_mul]
  rfl

theorem res_sum {ι : Type*} (s : Finset ι) (f : ι → Plane K) :
    d.res (∑ i ∈ s, f i) = ∑ i ∈ s, d.res (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [d.res_zero (dvd_zero d.P)]
  | @insert i s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,d.res_add,ih]

end Base
end J2.Trace
