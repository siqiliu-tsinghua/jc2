module

public import J2.ElevenFive.Flow
public import J2.ElevenFive.Reduction
public import J2.Light.Reflect

/-! # Reversing a nonbalanced bracket and normalizing the pure angle -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial GD

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


theorem rev_degree (ha : A.natDegree ≤ i) (hz : X^j ∣ A) :
    (reflect i A).natDegree ≤ i-j :=
  reflected_bound (natDegree_reflect_le.trans (max_le le_rfl ha)) (by rwa [reflect_reflect])

theorem rev_raise (ha : A.natDegree ≤ i) (j : ℕ) :
    reflect (j+i) A = X^j*reflect i A := by
  rw [← reflect_one,← reflect_mul _ _ (by simp) ha,one_mul]

theorem rev_monomial (ha : A.natDegree ≤ i) (hl : k ≤ j) :
    reflect (j+i) (X^k*A) = X^(j-k)*reflect i A := by
  rw [reflect_mul _ _ ((natDegree_X_pow _).le.trans hl) ha,reflect_monomial,revAt_le hl]

theorem rev_theta (ha : A.natDegree ≤ i) (hb : B.natDegree ≤ j) (m n : ℕ) :
    reflect (i+j) (theta m n A B) =
      ((m:K[X])*i-n*j)*reflect i A*reflect j B-theta m n (reflect i A) (reflect j B) := by
  rw [theta,reflect_sub,← map_natCast C,← map_natCast C,reflect_C_mul,reflect_C_mul,
    reflect_mul _ _ ((radial_le _).trans ha) hb,reflect_mul _ _ ha ((radial_le _).trans hb),
    reflect_radial ha,reflect_radial hb,map_natCast,map_natCast,theta]
  ring

theorem rev_normal (ha : A.natDegree = i) (hi : 0 < i) :
    A.leadingCoeff⁻¹ ≠ 0 ∧ (C A.leadingCoeff⁻¹*reflect i A).coeff 0 = 1 := by
  have hu := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hi.trans_eq ha.symm))
  refine ⟨inv_ne_zero hu,?_⟩
  rw [coeff_C_mul,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero,← ha,coeff_natDegree]
  exact inv_mul_cancel₀ hu

theorem Angle.pure (h : Angle A B κ) :
    Pure (C A.leadingCoeff⁻¹*reflect 12 A) (C B.leadingCoeff⁻¹*reflect 20 B)
      (-(A.leadingCoeff⁻¹*B.leadingCoeff⁻¹*κ)) := by
  obtain ⟨ha,hf⟩ := rev_normal h.da (by decide)
  obtain ⟨hb,hg⟩ := rev_normal h.db (by decide)
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  have hc := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha hb) h.ne)
  have hw : theta 5 3 (C a*A) (C b*B) = C (a*b*κ)*X^3 := by
    rw [theta_eq,derivative_C_mul,derivative_C_mul,map_mul,map_mul]
    push_cast
    linear_combination X*C a*C b*h.eqn
  have hh := reflect_theta (i := 12) (j := 20) ((natDegree_C_mul_le a A).trans h.da.le)
    ((natDegree_C_mul_le b B).trans h.db.le) (by decide : 5*12 = 3*20)
  rw [hw,reflect_C_mul,reflect_monomial,revAt_le (by decide),reflect_C_mul,reflect_C_mul] at hh
  have he : theta 5 3 (C a*reflect 12 A) (C b*reflect 20 B) = C (-(a*b*κ))*X^29 := by
    rw [map_neg,neg_mul]; exact (neg_eq_iff_eq_neg.mp hh.symm)
  have hd := theta_le 5 3 (C a*reflect 12 A) (C b*reflect 20 B)
  rw [he,natDegree_C_mul hc,natDegree_X_pow] at hd
  have df := scalar_le a (rev_degree h.da.le (show X^1 ∣ A by simpa using h.za))
  have dg := scalar_le b (rev_degree h.db.le h.zb)
  exact ⟨hf,hg,by unfold a b at *; omega,by unfold a b at *; omega,hc,he⟩

end J2.ElevenFive
