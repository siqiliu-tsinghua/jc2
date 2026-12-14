module

public import J2.Section.Infinity

/-! # Simultaneous interpolation at two finite points and infinity -/

@[expose] public section
noncomputable section
namespace J2.Section
open Polynomial TwoRoots

variable {K : Type*} [Field K] {P Q : Plane K} {A B D H R : Polynomial K}
    {f g : RatPlane K} {a b t : K}
    {p : Polynomial K} {d n : ℕ}

theorem reciprocal_value (h : p.natDegree ≤ d) :
    p.eval₂ (base K) (poly K X)⁻¹ = poly K (reflect d p) / poly K X^d := by
  let := invertibleOfNonzero (nz (X_ne_zero (R := K)))
  have he := eval₂_reflect_mul_pow (base K) (poly K X) d (reflect d p)
    (natDegree_reflect_le.trans (max_le le_rfl h))
  rw [reflect_reflect,invOf_eq_inv,eval_poly] at he
  exact (eq_div_iff (pow_ne_zero _ (nz X_ne_zero))).mpr he

theorem affine (ht : t ≠ 0) (a b : K) :
    ∃ L : Polynomial K, L.natDegree ≤ 1 ∧ L.eval 0 = a ∧ L.eval t = b := by
  refine ⟨C a+C ((b-a)/t)*X,?_,by simp,?_⟩
  · exact (natDegree_add_le ..).trans (max_le (by simp)
      ((natDegree_C_mul_le ..).trans (by simp)))
  rw [eval_add,eval_C,eval_mul,eval_C,eval_X,div_mul_cancel₀ _ ht]
  ring

/-- Division by X^d fixes the jet at infinity. An affine correction
prescribes both finite values with no further loss of depth. -/
theorem fit (ht : t ≠ 0) (a b : K) (D U : Polynomial K) (d : ℕ) :
    ∃ R : Polynomial K, R.eval 0 = a ∧ R.eval t = b ∧
      (X^d*R-D*U).natDegree ≤ d+1 := by
  let q := D*U /ₘ X^d
  let w := D*U %ₘ X^d
  have hw : w.natDegree ≤ d := by simpa [w] using natDegree_modByMonic_le (D*U) (monic_X_pow d)
  have he : w+X^d*q = D*U := modByMonic_add_div _ _
  obtain ⟨L,hl,h₀,h₁⟩ := affine ht (a-q.eval 0) (b-q.eval t)
  refine ⟨q+L,by rw [eval_add,h₀]; ring,by rw [eval_add,h₁]; ring,?_⟩
  rw [← he,show X^d*(q+L)-(w+X^d*q) = X^d*L-w by ring]
  exact (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans
    (by rw [natDegree_X_pow]; omega)) (by omega))

theorem interpolate (ht : t ≠ 0) (a b : K) (hd : D ≠ 0) (hm : d+2 ≤ D.natDegree)
    (hp : p.natDegree ≤ d+1) (h : Bound (dir 1 1) P n)
    (hh : Light.Deep (d+2) n (translateY p (atInfinity n P))) :
    ∃ R : Polynomial K, R.eval 0 = a ∧ R.eval t = b ∧
      Bounded (graph (poly K R / poly K D) P) := by
  obtain ⟨R,h₀,h₁,he⟩ := fit ht a b D (reflect (d+1) p) d
  have hl : (X*(X^d*R-D*reflect (d+1) p)).natDegree ≤ D.natDegree :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  refine ⟨R,h₀,h₁,at_depth h hh (Bounded.fraction hd hl) ?_⟩
  rw [reciprocal_value hp,map_mul,map_sub,map_mul,map_pow,map_mul,inv_pow,pow_add,pow_succ (poly K X)]
  have hx := nz (X_ne_zero (R := K))
  have hD := nz hd
  field_simp
  ring

end J2.Section
