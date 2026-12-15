module

public import J2.ElevenThird.Source
public import J2.ElevenFive.Scale

/-! # Dilations on the original polynomial rows -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial GD Good ElevenFive

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


def twist (a u : K) (k : ℕ) (f : K[X]) :=
  C (u*a^k)*dilate a⁻¹ f

theorem twist_deriv (ha : a ≠ 0) (n : ℕ) (u : K) (f : K[X]) :
    derivative (twist a u (n+1) f) = twist a u n (derivative f) := by
  rw [twist,derivative_C_mul,derivative_dilate,← mul_assoc,← map_mul,
    pow_succ,← mul_assoc,mul_assoc _ a a⁻¹,mul_inv_cancel₀ ha,mul_one,twist]

theorem scaled_X (ha : a ≠ 0) : (X:K[X]) = C a*dilate a⁻¹ X := by
  rw [dilate_X,← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]

theorem twist_radial (a u : K) (k : ℕ) (f : K[X]) :
    GD.radial (twist a u k f) = twist a u k (GD.radial f) := by
  rw [twist,GD.radial,derivative_C_mul,derivative_dilate,twist,GD.radial,map_mul (dilate a⁻¹),dilate_X]
  ring

theorem double_change (a u v : K) (p N : K[X]) :
    double (twist a (u*v) 37 p) (twist a v 28 N) =
      twist a (u*v^2) 65 (double p N) := by
  simp only [double,twist_radial]
  simp only [twist,map_mul,map_sub,map_ofNat,map_pow]
  ring

theorem correction_change (a u v : K) (A H : K[X]) :
    correction (twist a u 12 A) (twist a (v^2) 53 H) =
      twist a (u*v^2) 65 (correction A H) := by
  rw [correction,twist,twist,theta_change,twist,correction]
  simp only [map_mul,map_ofNat,map_pow]
  ring

theorem offset_change (a u : K) (n : ℕ) (p : K[X]) :
    offset (twist a u n p) = twist a u n (offset p) := by
  simp only [offset,twist_radial]
  simp only [twist,map_mul,map_sub,map_ofNat]
  ring

theorem lift_change (a u v : K) (N f : K[X]) :
    lift (twist a v 28 N) (twist a (u*v^2) 65 f) =
      twist a (u*v^3) 93 (lift N f) := by
  simp only [lift,offset_change,twist_radial]
  simp only [twist,map_mul,map_sub,map_ofNat,map_pow]
  ring

theorem twist_sum (a u : K) (n : ℕ) (p q : K[X]) :
    twist a u n p + twist a u n q = twist a u n (p+q) := by
  rw [twist,twist,twist,map_add,mul_add]

theorem twist_three (a u : K) (n : ℕ) (p : K[X]) :
    3*twist a u n p = twist a u n (3*p) := by
  rw [twist,twist,map_mul (dilate a⁻¹),map_ofNat]
  ring

theorem delta_change (ha : a ≠ 0) (u v : K) (A p : K[X]) (c : K) :
    delta (twist a u 12 A) (twist a (u*v) 37 p) (v*a^26*c) =
      twist a (u*v) 37 (delta A p c) := by
  rw [delta,twist_deriv ha 11]
  simp only [delta,twist,map_add,map_pow,map_mul,dilate_C]
  ring

theorem lower_change (ha : a ≠ 0) (u v : K) (A p N H : K[X]) (c d : K) :
    lower (twist a u 12 A) (twist a (u*v) 37 p) (twist a v 28 N) (twist a (v^2) 53 H)
      (v*a^26*c) (v^2*a^51*d) = twist a (u*v^2) 65 (lower A p N H c d) := by
  rw [lower,double_change,correction_change,twist_deriv ha 36,
    twist_deriv ha 11,twist_deriv ha 10]
  conv_lhs => rw [scaled_X ha]
  simp only [lower,twist,map_pow,map_mul,map_add,dilate_C,map_ofNat]
  ring

theorem upper_change (ha : a ≠ 0) (u v : K) (A p N H : K[X]) (c d : K) :
    upper (twist a u 12 A) (twist a (u*v) 37 p) (twist a v 28 N) (twist a (v^2) 53 H)
      (v*a^26*c) (v^2*a^51*d) = twist a (u*v^3) 93 (upper A p N H c d) := by
  rw [upper,double_change,correction_change,twist_three,twist_sum,twist_sum,lift_change,
    offset_change,twist_deriv ha 36,twist_deriv ha 35,
    twist_deriv ha 11,twist_deriv ha 10,twist_deriv ha 9]
  conv_lhs => rw [scaled_X ha]
  simp only [upper,twist,map_pow,map_mul,map_add,dilate_C,map_ofNat]
  ring

theorem target_change (ha : a ≠ 0) (u v : K) (A p N H : K[X]) (c d : K) :
    target (twist a u 12 A) (twist a (u*v) 37 p) (twist a v 28 N) (twist a (v^2) 53 H)
      (v*a^26*c) (v^2*a^51*d) = twist a (u^3*v^3) 117 (target A p N H c d) := by
  rw [target,upper_change ha,lower_change ha,delta_change ha]
  conv_lhs => rw [scaled_X ha]
  simp only [target,twist,map_pow,map_mul,map_add,map_sub,map_ofNat]
  ring

theorem column_change (ha : a ≠ 0) (u v : K) (A I : K[X]) :
    column (twist a u 12 A) (twist a (v^3) 78 I) =
      twist a (u^3*v^3) 117 (column A I) := by
  rw [column]
  conv_lhs => rw [scaled_X ha]
  unfold twist
  rw [theta_change,column]
  simp only [map_pow,map_mul]
  ring

theorem Condition.change (hc : Condition A p N H c d) (ha : a ≠ 0) (u v : K) :
    Condition (twist a u 12 A) (twist a (u*v) 37 p) (twist a v 28 N) (twist a (v^2) 53 H)
      (v*a^26*c) (v^2*a^51*d) := by
  obtain ⟨I,hi,ht⟩ := hc
  refine ⟨twist a (v^3) 78 I,?_,?_⟩
  · have hh := map_dvd (dilate a⁻¹) hi
    rw [map_pow,dilate_X,mul_pow] at hh
    exact dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans hh) _
  rw [target_change ha,column_change ha,show 5*twist a (u^3*v^3) 117 (target A p N H c d) +
      441*twist a (u^3*v^3) 117 (column A I) =
      twist a (u^3*v^3) 117 (5*target A p N H c d+441*column A I) by
        simp only [twist,map_mul,map_add,map_ofNat]; ring]
  exact scalar_le _ ((dilate_degree ..).trans ht)

end J2.ElevenThird
