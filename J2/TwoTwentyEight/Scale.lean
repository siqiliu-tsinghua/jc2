module

public import J2.TwoTwentyEight.Input

/-! # Weighted dilation of the endpoint system -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyEight
open Polynomial

variable {K : Type*} [Field K] {M U V D E : Polynomial K} {z ε k d u v w t r x y p q a b L R : K}

theorem Point.scale (h : Point M D E z ε d p q u w) (k : K) :
    Point M (C k*D) (C (k^2)*E) z ε (k*d) p q (k*u) w := by
  constructor <;> try simp only [derivative_C_mul,eval_mul,eval_C]
  · rw [h.first]; ring
  · rw [h.second]; ring
  · exact h.speed
  · linear_combination k*h.tangent
  linear_combination k^2*h.next

theorem scaled_variance {n : ℕ} {a b : Polynomial K}
    (h : (a*E-b*D^2).natDegree ≤ n) (k : K) :
    (a*(C (k^2)*E)-b*(C k*D)^2).natDegree ≤ n := by
  rw [show a*(C (k^2)*E)-b*(C k*D)^2 = C (k^2)*(a*E-b*D^2) by rw [map_pow]; ring]
  exact (natDegree_C_mul_le ..).trans h

theorem Constraints.scale (h : Constraints M D E L R) (k : K) :
    Constraints M (C k*D) (C (k^2)*E) (k*L) (k*R) := by
  cases h with
  | full hl hv =>
    exact .full (by rw [← mul_add,hl,mul_zero]) (scaled_variance hv _)
  | line hl hr hd hv =>
    refine .line (by rw [hl,mul_zero]) (by rw [hr,mul_zero]) ?_ (scaled_variance hv _)
    rw [coeff_C_mul,coeff_C_mul]
    rcases hd with h|h
    · exact .inl (by rw [h,mul_zero])
    exact .inr (by linear_combination k*h)
  | short hl hr hd hv =>
    exact .short (by rw [hl,mul_zero]) (by rw [hr,mul_zero]) ((natDegree_C_mul_le ..).trans hd)
      (scaled_variance hv _)
  | pair hd hl hv =>
    exact .pair ((natDegree_C_mul_le ..).trans hd)
      (by rw [coeff_C_mul,coeff_C_mul]; linear_combination k*hl) (scaled_variance hv _)

theorem scale_conditions {moving : Bool} (h : Conditions moving M D E L R) (k : K) :
    Conditions moving M (C k*D) (C (k^2)*E) (k*L) (k*R) := by
  cases moving
  · exact Constraints.scale h k
  obtain ⟨hl,hv,hc⟩ := h
  refine ⟨by rw [← mul_add,hl,mul_zero],scaled_variance hv _,?_⟩
  rw [meanTerm,reflect_C_mul,mul_pow,← map_pow,mul_assoc,coeff_C_mul,
    ← meanTerm,hc,mul_zero]

theorem Input.scale {moving : Bool} (h : Input M x p q y a b r d u v w t U V D E moving) (k : K) :
    Input M x p q y a b r (k*d) (k*u) (k*v) w t (C k*U) (C (k^2)*V) (C k*D) (C (k^2)*E) moving := by
  refine ⟨(natDegree_C_mul_le ..).trans h.ud,(natDegree_C_mul_le ..).trans h.vd,
    (natDegree_C_mul_le ..).trans h.dd,(natDegree_C_mul_le ..).trans h.ed,
    ?_,?_,?_,h.left.scale k,by rw [mul_left_comm]; exact h.right.scale k,?_⟩
  · rw [firstOp,GD.twoFactor_scale,← firstOp,h.first]
  · rw [secondOp,GD.twoFactor_scale,← secondOp,h.second,map_pow]; ring
  · convert dvd_mul_of_dvd_right h.remainder (C (k^2)) using 1
    rw [map_pow]; ring
  convert scale_conditions h.cases k using 1 <;> simp only [leftGap,rightGap,momentValue,momentSlope] <;> ring

end J2.TwoTwentyEight
