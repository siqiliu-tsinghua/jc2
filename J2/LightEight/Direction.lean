module

public import J2.LightEight.Panel

/-! # Solve the shift and the affine displacement from the two remaining quadratic tests -/

@[expose] public section
noncomputable section
namespace J2.LightEight
open Polynomial Poles Residue DoubleSeven

variable {K : Type*} [Field K] {P Q R W U : Plane K} {F G H E Z f : K[X]}
    {a b c d u v w e τ β α J t : K} {j k i r l : ℕ}
open TwoTwentyEight hiding Twin
variable {n : ℕ}
variable {p q ν μ x y z s h g d₀ d₁ ε : K}

private theorem two_base (w x : K) :
    rho 2 ((X-C w)^2*(C x*mid w^2)) = 0 := by
  have he : (X-C w)^2*(C x*mid w^2) =
      span K^2*C x+(C (prod w)^2*C x-2*span K*C (prod w)*C x) := by
    rw [mul_left_comm,← mul_pow,cross]
    ring
  rw [he,map_add,rho_dvd (dvd_mul_right _ _),zero_add]
  apply rho_short
  suffices (C (prod w)^2*C x-2*span K*C (prod w)*C x).natDegree ≤ 2 by omega
  compute_degree
  all_goals have := span_degree (K := K); omega

private theorem one_base (w x : K) :
    rho 2 ((X-C w)*(C x*mid w^2)) = x := by
  have he : (X-C w)*(C x*mid w^2) = span K*(C x*mid w)-C (prod w)*C x*mid w := by
    rw [mul_left_comm,sq,← mul_assoc (X-C w),cross]
    ring
  have hd : (C (prod w)*C x*mid w).natDegree ≤ 1 := by
    compute_degree
    all_goals have := mid_degree w; omega
  rw [he,map_sub,rho_lower 1,rho_short (k := 2) (by omega),residue_one]
  simp [mid]
  ring

def lineE (w e g : K) := C e*mid w+C (gap w*g)
def tau (w e b g x : K) := prod w*(e-b+g)+x

theorem Agree.direction (o : Agree w b t E F G H x y) (hq : row₂ w F G = quad w b x g) :
    ∃ e, E = lineE w e g ∧ t = tau w e b g x := by
  let e := E.eval 1-E.eval 0
  let d := E.eval 0-e*(w-1)
  have he : E = C e*mid w+C d := by
    conv_lhs => rw [linear_ends o.affine]
    simp only [e,d,mid,ends,chord,map_sub,map_one,map_mul]
    ring
  let A := C (prod w*g)+C b*mid w^2-E*mid w
  have ha : row₂ w F G-span K*E*mid w = C x*mid w^2+span K*A := by
    unfold A
    rw [hq,quad]
    ring
  have hm := o.second32
  rw [ha,mul_add,map_add,two_base,zero_add,mul_left_comm,rho_lower 1,residue_one] at hm
  have ht := o.second_extra
  rw [ha,mul_add,map_sub,map_add,one_base,mul_left_comm (X-C w) (span K),
    mul_comm (C t) (span K),mul_assoc (span K) (C t),
    rho_lower 1,rho_lower 1,residue_one,residue_one] at ht
  unfold A at hm ht
  rw [he] at hm ht
  simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X,mid,eval_one,prod] at hm ht
  refine ⟨e,?_,?_⟩
  · have hh : d = gap w*g := by
      apply mul_left_cancel₀ o.ne
      unfold prod gap
      linear_combination hm
    rw [he,hh,lineE]
  · unfold tau prod
    linear_combination -ht

theorem Agree.profile (o : Agree w b t E F G H x y) :
    ∃ e g, E = lineE w e g ∧ t = tau w e b g x ∧
      G = F^2+C (x-1)*mid w^2+span K*(C (prod w*g)+C b*mid w^2) := by
  obtain ⟨g,hg⟩ := o.panel
  obtain ⟨e,he,ht⟩ := o.direction hg
  refine ⟨e,g,he,ht,?_⟩
  rw [row₂,var₂,quad] at hg
  rw [map_sub,map_one]
  linear_combination hg

end J2.LightEight
