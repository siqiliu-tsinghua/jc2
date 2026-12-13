module

public import J2.Univariate.Change

/-! # Powers and nonzero orders of a reversed polynomial -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] {z : K}

open Polynomial in
theorem reverse_pow (f : Polynomial K) (n : ℕ) : (f^n).reverse = f.reverse^n := by
  induction n with
  | zero => simpa only [pow_zero,map_one] using reverse_C (1:K)
  | succ n ih => rw [pow_succ,reverse_mul_of_domain,ih,pow_succ]

open Polynomial in
theorem order_reverse (f : Polynomial K) (hz : z ≠ 0) :
    f.reverse.rootMultiplicity z⁻¹ = f.rootMultiplicity z := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨q,he,hq⟩ := order_factor hf z
  let _ := invertibleOfNonzero hz
  have hn : ¬q.reverse.IsRoot z⁻¹ := by
    simpa only [IsRoot,invOf_eq_inv,eval₂_id] using
      mt (eval₂_reverse_eq_zero_iff (RingHom.id K) z q).mp
        (by rwa [eval₂_id] : eval₂ (RingHom.id K) z q ≠ 0)
  have hl : (X-C z).reverse = 1-C z*X := by
    rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one]
  have hs : (1-C z*X).rootMultiplicity z⁻¹ = 1 := by
    apply simple_order
    · simp [hz]
    · simp [hz]
  have ht : 1-C z*X ≠ 0 := fun h => by simp [h] at hs
  have hu : q.reverse ≠ 0 := fun h => hn (by rw [h]; simp)
  conv_lhs => rw [he,reverse_mul_of_domain,reverse_pow,hl]
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ ht) hu),
    rootMultiplicity_eq_zero hn,order_pow ht,hs,mul_one,add_zero]

end J2
