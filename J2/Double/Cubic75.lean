module

public import J2.Double.Cubic75Rows

/-! # Contradiction for the twofold root at (50,75)

For t = V/U the high equations give S(t) = 0, and the remaining
constant remainder is a square up to the factor 4. If t(0) is nonzero
then U³ has exactly one term. The two source coefficients locate t(0)
at the very point where the border is known to be nonzero.
-/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Double.Cubic

variable {K : Type*} [Field K] [CharZero K] {A B U V W D R t G : Polynomial K}

theorem nonvanishing (hr : rem2 A U V W = 0)
    (h : TwoRows (U^3-3*rem0 B U V W) (U^2*V) G) : U ≠ 0 := by
  intro hu
  have hv : V = 0 := by simpa [rem2,hu] using hr
  have hd := h.degree
  rw [hu,rem0,hv,zero_pow (by decide : 3 ≠ 0),mul_zero,sub_zero,zero_sub,
    natDegree_neg,← map_ofNat (C : K →+* Polynomial K),natDegree_C_mul (by norm_num),
    natDegree_pow] at hd
  omega

theorem zero_case (hu : U ≠ 0) (hl : U.natDegree ≤ 8) (h₀ : U.eval 0 = 0)
    (h : TwoRows (U^3-3*R) (U^3*t) G) (ht : t.eval 0 = 0)
    (he : t^3+A*t+B = 0) (hr : 4*R = (U*(A+3*t^2))^2) :
    A.eval 0 = 0 ∧ B.eval 0 = 0 := by
  have hd : X^20 ∣ U^2*(4*U-3*(A+3*t^2)^2) := by
    rw [show U^2*(4*U-3*(A+3*t^2)^2) = 4*(U^3-3*R) by linear_combination 3*hr]
    exact dvd_mul_of_dvd_right h.low _
  have hz := xt_cancel (pow_ne_zero 2 hu) hd (by rw [natDegree_pow]; omega)
  have hh := congrArg (eval 0) he
  simp [ht,h₀] at hz hh
  exact ⟨hz,hh⟩

theorem nonzero_case (hu : U ≠ 0) (ht : t.eval 0 ≠ 0)
    (h : TwoRows (U^3-3*R) (U^3*t) G) (hr : 4*R = D^2) :
    t.eval 0 = G.eval 0 := by
  have ht' : t ≠ 0 := fun he => ht (by rw [he,eval_zero])
  have hu' := pow_ne_zero 3 hu
  have hd := xt_mul hu' ht' h.div
  rw [xt_zero ht,add_zero] at hd
  have hb := h.bound
  rw [natDegree_mul hu' ht',natDegree_pow] at hb
  have hk : (U^3).natDegree ≤ 21 := by rw [natDegree_pow]; omega
  have hs := polynomial_single_of_bounds hd hk
  have hR : R.natDegree ≤ 21 := by
    have hn := natDegree_sub_le (U^3) (U^3-3*R)
    rw [h.degree,sub_sub_cancel,← map_ofNat (C : K →+* Polynomial K),natDegree_C_mul (by norm_num)] at hn
    omega
  have hr' : R.natDegree < 21 := by
    have hq := congrArg natDegree hr
    rw [← map_ofNat (C : K →+* Polynomial K),natDegree_C_mul (by norm_num),natDegree_pow] at hq
    omega
  have he : (U^3-3*R).coeff 21 = (U^3).coeff 21 := by
    rw [coeff_sub,coeff_ofNat_mul,coeff_eq_zero_of_natDegree_lt hr',mul_zero,sub_zero]
  have hn := h.nonzero
  rw [he] at hn
  apply mul_left_cancel₀ hn
  have e := h.link
  conv_lhs at e => rw [hs,mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,
    Nat.sub_self,coeff_zero_eq_eval_zero]
  rwa [he] at e

theorem no75 {S T L : Plane K} {J : K} (h : Small 5 3 2 21 2 1 S T L G J) : False := by
  obtain ⟨hr,hs,he⟩ := compare75 h
  have hu := nonvanishing hr he
  obtain ⟨t,ht,ht',_,hR⟩ := factor hu hr hs
  rw [show (slice T 2)^2*slice T 1 = (slice T 2)^3*t by rw [ht]; ring] at he
  by_cases hz : t.eval 0 = 0
  · obtain ⟨ha,hb⟩ := zero_case hu (h.tw.slice_degree (by decide)) (h.t_zero _) he hz ht' hR
    apply h.split (by decide) (by decide)
    rw [border_form h,ha,hb]; simp
  · have hg := nonzero_case hu hz he hR
    apply h.shifted
    rw [border_form h,← hg,eval_add,eval_add,eval_pow,eval_X,eval_mul,eval_C,eval_C]
    simpa using congrArg (eval 0) ht'

end J2.Double.Cubic
