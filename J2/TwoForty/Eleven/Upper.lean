module

public import J2.TwoForty.Eleven.Physical
public import J2.TwoForty.Eleven.Flow
public import J2.TwoForty.Eleven.Parameters
public import J2.TwoForty.Eleven.Reduction

/-! # Upper coefficients of the resonant second variation -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven
open Polynomial

variable {K : Type*} [Field K] {P Q A B : Plane K} {b t κ a d e c u v : K}
    {m n i j k r : ℕ} {f g S T W U : Polynomial K}


theorem narrow_product (h : U.natDegree ≤ 13) (f : Polynomial K) (i : ℕ) :
    (f*U).coeff i = ∑ j ∈ Finset.range 14,
      if j ≤ i then f.coeff (i-j)*U.coeff j else 0 := by
  conv_lhs => rw [U.as_sum_range_C_mul_X_pow' (by omega : U.natDegree < 14),Finset.mul_sum,
    ← lcoeff_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lcoeff_apply,← mul_assoc,coeff_mul_X_pow',coeff_mul_C]

theorem act_coeff (h : U.natDegree ≤ 13) (f : Polynomial K) (i r : ℕ) :
    (act r f U).coeff i = ∑ j ∈ Finset.range 14, if j ≤ i then
      (5*(i:K)-2*r-(5+(r:K))*j)*f.coeff (i-j)*U.coeff j else 0 := by
  rw [act,coeff_sub,narrow_product h,narrow_product ((GD.radial_le _).trans h),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i hj
    rw [coeff_sub,← map_ofNat C (n := 5),← map_ofNat C (n := 2),← map_natCast C,← map_mul,
      coeff_C_mul,coeff_C_mul,coeff_C_mul,GD.radial_coeff,GD.radial_coeff,Nat.cast_sub hj]
    ring
  simp

def adjustedU (d t : K) (U : Polynomial K) := C (t⁻¹^2)*Good.dilate d⁻¹ U

def data (d t : K) (U : Polynomial K) (u v : K) :=
  point (adjustedU d t U) (d*t⁻¹^3*u) (t⁻¹^3*v) 1

theorem data_main (d t : K) (U : Polynomial K) (u v : K) (j : ℕ) :
    (data d t U u v).main j = t⁻¹^2*(U.coeff j*d⁻¹^j) := by
  simp only [data,point,adjustedU,coeff_C_mul,Good.coeff_dilate]

theorem upper_eq (hd : d ≠ 0) (hU : U.natDegree ≤ 13) (hf : f.natDegree ≤ 3*r)
    (hi : i ≤ 3*r) (a t u v : K) :
    upper r i (lead d a (3*r) f) (data d t U u v) =
      t⁻¹^2*lead d a (3*r) (act r f U) i := by
  rw [lead_eq d a (act r f U) hi,act_coeff hU,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i hj
    rw [lead_eq _ _ _ (by omega : i+j ≤ 3*r),data_main,Nat.cast_sub hi,pow_add,
      show 3*r-i-j = 3*r-(i+j) by omega]
    push_cast
    have hr : d^j*d⁻¹^j = 1 := by rw [← mul_pow,mul_inv_cancel₀ hd,one_pow]
    linear_combination (13*(r:K)-5*i-(5+(r:K))*j)*a*f.coeff (3*r-(i+j))*d^i*t⁻¹^2*U.coeff j*hr
  rw [lead_zero _ _ hf (by omega : 3*r < i+j)]
  ring

theorem high_eq (hd : d ≠ 0) (hU : U.natDegree ≤ 13) (hf : f.natDegree ≤ 9)
    (i : ℕ) (a t u v : K) :
    high (lead d a 9 f) (data d t U u v) i =
      t⁻¹^2*a*(act 3 f U).coeff (9+i)*d⁻¹^i := by
  rw [act_coeff hU,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : i ≤ j
  · rw [ite_eq_left hj]
    by_cases hk : j ≤ 9+i
    · rw [ite_eq_left hk,lead_eq _ _ _ (by omega : j-i ≤ 9),data_main,
        show 9+i-j = 9-(j-i) by omega]
      have hr : d^(j-i)*d⁻¹^j = d⁻¹^i := by
        rw [show d⁻¹^j = d⁻¹^(j-i)*d⁻¹^i by rw [← pow_add,Nat.sub_add_cancel hj],
          ← mul_assoc,← mul_pow,mul_inv_cancel₀ hd,one_pow,one_mul]
      push_cast
      linear_combination (39+(5:K)*i-8*j)*a*f.coeff (9-(j-i))*t⁻¹^2*U.coeff j*hr
    rw [ite_eq_right hk,lead_zero _ _ hf (by omega : 9 < j-i)]
    ring
  rw [ite_eq_right hj,ite_eq_left (by omega : j ≤ 9+i),
    coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < 9+i-j)]
  ring

end J2.TwoForty.AtEleven
