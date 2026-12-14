module

public import J2.Trace.Arc
public import J2.Moment.Unit
public import J2.Light.Variance

/-! # Trace of a source primitive on a cluster of positive width -/

@[expose] public section
noncomputable section
namespace J2.Trace
open MvPolynomial Light

variable {K : Type*} [Field K] {P Q B S : Plane K} {a m N E F n i j : ℕ}
    {p u T : Polynomial K} {J : K}

theorem Base.res_order (d : Base K) {U : Plane K} (h : x K^N ∣ U) :
    Polynomial.X^N ∣ d.res U := by
  obtain ⟨V,rfl⟩ := h
  rw [← along_X,← map_pow,d.res_along]
  exact dvd_mul_right _ _

theorem Base.res_product (d : Base K) (h : x K^N ∣ P-d.P*along p) (U : Plane K) :
    Polynomial.X^N ∣ d.res (P*U) := by
  have he := d.res_order (dvd_mul_of_dvd_left h U)
  rwa [sub_mul,d.res_sub,d.res_zero (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),sub_zero] at he

theorem deep_euler (hp : Bound (axis 1) P m) (hd : Deep a (m*a) P) :
    x K^a ∣ y K*pderiv 1 P-m*P := by
  apply x_pow_dvd
  intro d h
  by_contra! hi
  apply mem_support_iff.mp h
  rw [← idx_eta d,← entry,← slice_coeff,slice_sub,slice_euler_y,slice_nat]
  rcases lt_trichotomy (d 1) m with hl|hl|hl
  · have hh := hd.row (i := a) (j := d 1) (by nlinarith)
    rw [← sub_mul,← Polynomial.C_eq_natCast,← Polynomial.C_eq_natCast,← map_sub,
      Polynomial.coeff_C_mul,Polynomial.X_pow_dvd_iff.mp hh _ hi,mul_zero]
  · rw [hl,sub_self,Polynomial.coeff_zero]
  rw [hp.slice_zero (by omega),mul_zero,mul_zero,sub_zero,Polynomial.coeff_zero]

theorem Base.deep_product (d : Base K) (h : Moment.Model P d.P u d.m N)
    (hp : Bound (axis 1) P d.m) (hd : Deep a (d.m*a) P) (ha : a ≤ N)
    (U : Plane K) : Polynomial.X^a ∣ d.tr (y K*U) := by
  have he : x K^a ∣ d.P-along u*P := by
    apply (pow_dvd_pow _ ha).trans
    convert dvd_sub (dvd_mul_of_dvd_right h.unit d.P) (dvd_mul_of_dvd_right h.repr (along u)) using 1
    ring
  obtain ⟨V,hv⟩ := he
  have ht := congrArg (pderiv 1) hv
  rw [map_sub,pderiv_mul,along_dy,zero_mul,zero_add,pderiv_mul,pderiv_pow,
    show pderiv 1 (x K) = 0 by simp [x],mul_zero,zero_mul,zero_add] at ht
  have hr : x K^a ∣ y K*pderiv 1 d.P-d.m*d.P := by
    obtain ⟨L,hl⟩ := deep_euler hp hd
    refine ⟨along u*L+y K*pderiv 1 V-d.m*V,?_⟩
    linear_combination y K*ht-(d.m:Plane K)*hv+along u*hl
  have hh := d.res_order (dvd_mul_of_dvd_left hr U)
  rwa [sub_mul,d.res_sub,d.res_zero (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),sub_zero,
    mul_right_comm,← tr] at hh

theorem Base.deep_trace (d : Base K) (h : Moment.Model P d.P u d.m N)
    (hp : Bound (axis 1) P d.m) (hd : Deep a (d.m*a) P) (ha : a ≤ N)
    (hi : i < a) (p : Polynomial K) (j : ℕ) :
    (d.tr ((y K+along p)^j)).coeff i = d.m*(p^j).coeff i := by
  have hh := sub_dvd_pow_sub_pow (y K+along p) (along p) j
  rw [add_sub_cancel_right,← map_pow] at hh
  obtain ⟨U,hU⟩ := hh
  have he := Polynomial.X_pow_dvd_iff.mp (d.deep_product h hp hd ha U) i hi
  rw [← hU,tr,sub_mul,d.res_sub,d.res_along,d.res_dy,mul_comm (p^j),
    Polynomial.coeff_sub,Polynomial.coeff_natCast_mul,sub_eq_zero] at he
  exact he

theorem Base.primitive_res (d : Base K) (h : Moment.Model P d.P u d.m N)
    (hs : pderiv 1 S = P*pderiv 1 Q)
    (ht : radial (E+F:ℤ) S - P*radial F Q - C J*x K^n*B = along T)
    (hn : J ≠ 0) (he : i+n = E+F) (hi : E+F < N) (hz : T.coeff (E+F) = 0) :
    (d.tr B).coeff i = 0 := by
  have hh : localJac E (E+F:ℤ) d.P S =
      P*localJac E F d.P Q -
      (along (Polynomial.C J*Polynomial.X^n)*(B*pderiv 1 d.P)+along T*pderiv 1 d.P) := by
    rw [localJac,localJac,hs,map_mul,along_C,map_pow,along_X]
    linear_combination -(pderiv 1 d.P)*ht
  have hu := d.local_trace E (E+F:ℤ) S
  rw [hh,d.res_sub,d.res_add,d.res_along,d.res_along,d.res_dy,← tr] at hu
  have hv := congrArg (fun p : Polynomial K => p.coeff (E+F)) hu
  rw [coeff_eulerOp,one_mul,Nat.cast_add,sub_self,Int.cast_zero,zero_mul,
    Polynomial.coeff_neg,Polynomial.coeff_sub,
    Polynomial.X_pow_dvd_iff.mp (d.res_product h.repr _) _ hi,
    zero_sub,neg_neg,Polynomial.coeff_add,mul_comm T,Polynomial.coeff_natCast_mul,hz,mul_zero,
    add_zero,mul_assoc,Polynomial.coeff_C_mul,← he,Polynomial.coeff_X_pow_mul] at hv
  exact (mul_eq_zero.mp hv.symm).resolve_left hn

/-- If all roots agree to width a, their common translation has the same
resonant coefficient as the finite trace, even when the width does not yet
reach the regular level. -/
theorem mean_resonance [CharZero K] (hj : localJac E F P Q = pderiv 1 (C J*x K^n*y K^j))
    (hp : Bound (axis 0) P E) (hq : Bound (axis 0) Q F)
    (hy : Bound (axis 1) P m) (ht : (slice P m).eval 0 = 1)
    (hd : Deep a (m*a) (translateY p P)) (hm : 0 < m) (hj' : 0 < j)
    (hn : J ≠ 0) (he : i+n = E+F) (hi : i < a) :
    (p^j).coeff i = 0 := by
  obtain ⟨S,hS,T,hT⟩ := primitive_of_derivative hj
  have hz := primitive_row hT (by
    intro k l he hk
    rcases lt_or_gt_of_ne hk with hk|hk
    · exact .inr (Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hq.slice_degree (n := F) (by simp)) (by omega)))
    exact .inl (Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hp.slice_degree (n := E) (by simp)) hk)))
  rw [slice_mul] at hz
  simp [slice_y_pow,hj'.ne'] at hz
  have hs : pderiv 1 (translateY p S) = translateY p P*pderiv 1 (translateY p Q) := by
    simp only [translateY,pderiv_subst,hS,map_mul,
      show pderiv 1 (x K) = 0 by simp [x],map_add,show pderiv 1 (y K) = 1 by simp [y],
      along_dy,add_zero,mul_zero,mul_one,zero_add]
  have hr := translate_primitive hS hT (y K+along p)
  rw [map_mul,map_mul,subst_C,map_pow,subst_x,map_pow,subst_y] at hr
  obtain ⟨B,u,h⟩ := Moment.model (hy.translateY p) ((hy.translateY_top p).symm ▸ ht) (E+F+a+1)
  let d : Base K := ⟨B,m,hm,h.monic⟩
  have hh := d.primitive_res h hs hr hn he (by omega) hz
  rw [d.deep_trace h (hy.translateY p) hd (by omega) hi] at hh
  exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

end J2.Trace
