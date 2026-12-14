module

public import J2.Moment.Free
public import J2.Light.Reflect
public import J2.Light.Variance

/-! # Degree drop and variance under simultaneous reflection -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Polynomial

variable {K : Type*} [Field K] {P : Plane K} {d m M i a : ℕ} {G : Polynomial K}

theorem Box.reflection (h : Box P m M) (hi : i ≤ m) :
    slice (turn m M P) (m-i) = reflect M (coeffX P i) := by
  ext j
  rw [slice_coeff,coeff_reflect,coeffX_coeff]
  rcases le_or_gt j M with hj|hj
  · rw [revAt_le hj,h.read (Nat.add_sub_of_le hi) (Nat.sub_add_cancel hj)]
  rw [revAt_eq_self_of_lt hj,← slice_coeff,← coeffX_coeff,
    coeff_eq_zero_of_natDegree_lt (((turn_bound m M P).left.slice_degree (n := M) (j := m-i) (by simp)).trans_lt hj)]
  exact (coeff_eq_zero_of_natDegree_lt ((h.right.horizontal_degree i).trans_lt hj)).symm

theorem Box.degree (h : Box P m M) (hi : i ≤ m)
    (hd : X^d ∣ slice (turn m M P) (m-i)) : (coeffX P i).natDegree ≤ M-d := by
  rw [h.reflection hi] at hd
  exact reflected_bound (h.right.horizontal_degree _) hd

private theorem reflect_variance {A B D : Polynomial K} (h₀ : A.natDegree ≤ M)
    (h₁ : B.natDegree ≤ M) (h₂ : D.natDegree ≤ M)
    (ht : X^(2*a) ∣ 2*(m:Polynomial K)*reflect M A*reflect M D-
      ((m:Polynomial K)-1)*reflect M B^2) :
    (2*(m:Polynomial K)*A*D-((m:Polynomial K)-1)*B^2).natDegree ≤ M+M-2*a := by
  have hc : (2:Polynomial K)*m = C (2*(m:K)) := by rw [map_mul,map_ofNat,map_natCast]
  have he : (m:Polynomial K)-1 = C ((m:K)-1) := by rw [map_sub,map_one,map_natCast]
  rw [hc,he,mul_assoc (C (2*(m:K))),sq B]
  apply reflected_bound (m := M+M) (n := 2*a)
  · exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans
      (natDegree_mul_le.trans (Nat.add_le_add h₀ h₂))) ((natDegree_C_mul_le ..).trans
      (natDegree_mul_le.trans (Nat.add_le_add h₁ h₁))))
  rw [reflect_sub,reflect_C_mul,reflect_C_mul,reflect_mul _ _ h₀ h₂,reflect_mul _ _ h₁ h₁,
    ← hc,← he,← mul_assoc (2*(m:Polynomial K)),← sq (reflect M B)]
  exact ht

/-- Common width a in the reciprocal coordinate entails a loss of
2a degrees in the quadratic combination of the first three rows. -/
theorem Box.variance (h : Box P m M) (hm : 2 ≤ m)
    (hd : Light.Deep a (m*a) (move G (turn m M P))) :
    (2*(m:Polynomial K)*border P*coeffX P 2-
      ((m:Polynomial K)-1)*(coeffX P 1)^2).natDegree ≤ M+M-2*a := by
  rw [show move G = translateY (-G) by simp [move,moveY,translateY,sub_eq_add_neg]] at hd
  have ht := (Light.variance (r := m) (a := a) (p := -G) (turn_bound m M P).right hm hd).2
  rw [← coeffX_zero P]
  apply reflect_variance (h.right.horizontal_degree 0)
    (h.right.horizontal_degree 1) (h.right.horizontal_degree 2)
  rw [← h.reflection (Nat.zero_le m),← h.reflection hm,← h.reflection (by omega : 1 ≤ m)]
  exact ht

end J2.Moment
