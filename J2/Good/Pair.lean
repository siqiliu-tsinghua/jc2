module

public import J2.Good.Orders

/-! # Two normalized linear factors from a bound on the support of the roots -/

@[expose] public section
noncomputable section
namespace J2.Good
open Polynomial

variable {K : Type*} [Field K] {f : Polynomial K} {a b : K}

theorem linear_zero (a : K) : (linear a).coeff 0 = 1 := by simp [linear]

theorem linear_ne (a : K) : linear a ≠ 0 := ne_zero (linear_zero a)

theorem linear_at (ha : a ≠ 0) :
    linear (-a⁻¹) = (X-C a)*C (-a⁻¹) := by
  rw [linear,sub_mul,← map_mul,mul_neg,mul_inv_cancel₀ ha,map_neg,map_neg,map_one]
  ring

theorem pair [IsAlgClosed K] (h0 : f.coeff 0 = 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (h : ∀ t, a ≠ t → b ≠ t → f.rootMultiplicity t = 0) :
    f = linear (-a⁻¹)^f.rootMultiplicity a * linear (-b⁻¹)^f.rootMultiplicity b := by
  obtain ⟨u,hu,hu'⟩ := order_factor (ne_zero h0) a
  let m := f.rootMultiplicity a
  let v := C ((-a)^m)*u
  have hm : (-a)^m ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr ha)
  have hv : f = linear (-a⁻¹)^m*v := by
    rw [linear_at ha,mul_pow]
    unfold v
    rw [mul_assoc,← mul_assoc (C _ ^ m),← map_pow,← map_mul,← mul_pow,neg_mul_neg,
      inv_mul_cancel₀ ha,one_pow,map_one,one_mul]
    exact hu
  have hv₀ : v.coeff 0 = 1 := by
    rw [hv,coeff_zero_eq_eval_zero,eval_mul,eval_pow,← coeff_zero_eq_eval_zero,linear_zero,
      one_pow,one_mul,← coeff_zero_eq_eval_zero] at h0
    exact h0
  have ho (t : K) (ht : a ≠ t) : f.rootMultiplicity t = v.rootMultiplicity t := by
    rw [hv,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (linear_ne _)) (ne_zero hv₀)),
      rootMultiplicity_eq_zero (by simp [linear_at ha,IsRoot,sub_ne_zero.mpr ht.symm,ha]),zero_add]
  have hs : ∀ t, b ≠ t → v.rootMultiplicity t = 0 := by
    intro t ht
    by_cases he : a = t
    · subst t
      exact rootMultiplicity_eq_zero (by simp [IsRoot,v,hm,hu'])
    rw [← ho t he,h t he ht]
  rw [ho b hab,← single hv₀ hb hs]
  exact hv

end J2.Good
