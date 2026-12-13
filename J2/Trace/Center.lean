module

public import J2.Trace.Moment
public import J2.Lower.Primitive

/-! # The forbidden translation at the logarithmic index

Take the finite trace of a primitive of P dQ along P = 0. The possible
constant of integration is separated before reading the resonant coefficient.
Only polynomial differentiation and finite monic division are used. -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Trace

variable {K : Type*} [Field K] {P Q W : Plane K} {E F c n : ℕ} {J : K}

theorem slice_euler_y (P : Plane K) (j : ℕ) :
    slice (y K*pderiv 1 P) j = j*slice P j := by
  cases j with
  | zero =>
    rw [slice_mul]
    simp [show slice (y K) 0 = 0 from by simpa using slice_y_pow (K := K) 1 0]
  | succ j => rw [slice_y_mul,slice_dy,Nat.cast_succ]

theorem Base.first_moment (d : Base K) : d.tr (y K) = -slice d.P (d.m-1) := by
  let R := y K*pderiv 1 d.P - d.m*d.P
  have hr : Low R d.m := by
    apply horizontal_bound
    intro j hj
    unfold R
    rw [slice_sub,slice_euler_y,slice_nat]
    rcases (show d.m ≤ j by omega).eq_or_lt with h|h
    · rw [h,sub_self]
    · rw [d.monic.bound.slice_zero (by omega),mul_zero,mul_zero,sub_self]
  unfold Base.tr
  rw [d.res_of hr (by unfold R; rw [sub_sub_cancel]; exact dvd_mul_left _ _)]
  unfold R
  rw [slice_sub,slice_euler_y,slice_nat,Nat.cast_sub d.pos,Nat.cast_one]
  ring

theorem Base.res_dy (d : Base K) : d.res (pderiv 1 d.P) = (d.m:Polynomial K) := by
  have hh : Low (pderiv 1 d.P) d.m := by
    apply horizontal_bound
    intro j hj
    rw [slice_dy,d.monic.bound.slice_zero (by omega),mul_zero]
  rw [d.res_low hh,slice_dy,Nat.sub_add_cancel d.pos,d.monic.top,
    Nat.cast_sub d.pos,Nat.cast_one,sub_add_cancel,mul_one]

variable [CharZero K]

theorem constant_y (h : pderiv 1 W = 0) : W = along (slice W 0) := by
  apply slice_ext
  intro j
  rw [slice_along]
  cases j with
  | zero => simp
  | succ j =>
    have hh := slice_dy W j
    rw [h,slice_zero,← Nat.cast_succ] at hh
    rw [ite_eq_right (by omega)]
    exact (mul_eq_zero.mp hh.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

theorem primitive_of_derivative (hj : localJac E F P Q = pderiv 1 W) :
    ∃ S : Plane K, pderiv 1 S = P*pderiv 1 Q ∧
      ∃ T : Polynomial K, radial (E+F:ℤ) S - P*radial F Q - W = along T := by
  obtain ⟨S,hS⟩ := partial_surjective 1 (P*pderiv 1 Q)
  refine ⟨S,hS,_,constant_y ?_⟩
  rw [map_sub,map_sub,pderiv_mul]
  unfold localJac radial at hj
  unfold radial
  simp only [Int.cast_natCast] at hj
  simp only [map_sub,map_add,pderiv_mul,hS,Int.cast_add,Int.cast_natCast,
    show pderiv 1 (x K) = 0 by simp [x],Derivation.map_natCast]
  rw [pderiv_comm 1 0 S,hS,pderiv_mul,pderiv_comm 1 0 Q]
  linear_combination hj

theorem primitive (hj : localJac E F P Q = C J*x K^n) :
    ∃ S : Plane K, pderiv 1 S = P*pderiv 1 Q ∧
      ∃ T : Polynomial K, radial (E+F:ℤ) S - P*radial F Q - C J*x K^n*y K = along T :=
  primitive_of_derivative (by rw [hj]; simp [x,y])

omit [CharZero K] in
theorem radial_row (P : Plane K) (E i : ℕ) :
    (slice (radial E P) 0).coeff i = ((E:K)-i)*(slice P 0).coeff i := by
  rw [slice_radial,show (↑(E:ℤ):Polynomial K)*slice P 0 -
    Polynomial.X*Polynomial.derivative (slice P 0) = eulerOp E 1 (slice P 0) by simp [eulerOp],
    coeff_eulerOp,one_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

omit [CharZero K] in
theorem primitive_row {S : Plane K} {T : Polynomial K}
    (h : radial (E+F:ℤ) S - P*radial F Q - W = along T)
    (hgap : ∀ i j : ℕ, i+j = E+F → i ≠ E →
      (slice P 0).coeff i = 0 ∨ (slice Q 0).coeff j = 0) :
    T.coeff (E+F) = -(slice W 0).coeff (E+F) := by
  have ht := congrArg (fun U : Plane K => slice U 0) h
  simp only [slice_sub,slice_mul,zero_add,Finset.range_one,Finset.sum_singleton,
    Nat.sub_zero,slice_along,ite_true,← Nat.cast_add] at ht
  rw [← ht,Polynomial.coeff_sub,Polynomial.coeff_sub,radial_row,sub_self,zero_mul,
    Polynomial.coeff_mul,Finset.sum_eq_zero,sub_zero,zero_sub]
  rintro ⟨i,j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  change i+j = E+F at hij
  change (slice P 0).coeff i*(slice (radial F Q) 0).coeff j = 0
  rw [radial_row]
  by_cases hi : i = E
  · rw [show j = F by omega,sub_self,zero_mul,mul_zero]
  rcases hgap i j hij hi with hv|hv
  · rw [hv,zero_mul]
  · rw [hv,mul_zero,mul_zero]

omit [CharZero K] in
theorem primitive_constant {S : Plane K} {T : Polynomial K}
    (h : radial (E+F:ℤ) S - P*radial F Q - C J*x K^n*y K = along T)
    (hp : ∀ i < E, (slice P 0).coeff i = 0)
    (hq : ∀ i < F, (slice Q 0).coeff i = 0) : T.coeff (E+F) = 0 := by
  have ht := primitive_row h (by
    intro i j he hi
    exact (lt_or_gt_of_ne hi).elim (fun h => Or.inl (hp i h)) (fun _ => Or.inr (hq j (by omega))))
  have hy : slice (y K) 0 = 0 := by simpa using slice_y_pow (K := K) 1 0
  rw [ht,slice_mul]
  simp [hy]

theorem Base.center_resonance (d : Base K) (hj : localJac E F d.P Q = C J*x K^n)
    (hn : J ≠ 0) (he : c+n = E+F)
    (hp : ∀ i < E, (slice d.P 0).coeff i = 0)
    (hq : ∀ i < F, (slice Q 0).coeff i = 0) :
    entry d.P c (d.m-1) = 0 := by
  obtain ⟨S,hS,T,hT⟩ := primitive hj
  have ht := primitive_constant hT hp hq
  have hh : localJac E (E+F:ℤ) d.P S =
      d.P*localJac E F d.P Q -
      (along (Polynomial.C J*Polynomial.X^n)*(y K*pderiv 1 d.P)+along T*pderiv 1 d.P) := by
    rw [localJac,localJac,hS,map_mul,along_C,map_pow,along_X]
    linear_combination -(pderiv 1 d.P)*hT
  have h := d.local_trace E (E+F:ℤ) S
  rw [hh,d.res_sub,d.res_zero (dvd_mul_right _ _),zero_sub,neg_neg,d.res_add,
    d.res_along,d.res_along,d.res_dy,← tr,d.first_moment] at h
  have hv := congrArg (fun p : Polynomial K => p.coeff (E+F)) h
  rw [coeff_eulerOp,one_mul,Nat.cast_add,sub_self,Int.cast_zero,zero_mul,Polynomial.coeff_add,
    mul_comm T,Polynomial.coeff_natCast_mul,ht,mul_zero,add_zero,mul_assoc,Polynomial.coeff_C_mul,
    ← he,Polynomial.coeff_X_pow_mul,Polynomial.coeff_neg,slice_coeff] at hv
  exact neg_eq_zero.mp ((mul_eq_zero.mp hv.symm).resolve_left hn)

end J2.Trace
