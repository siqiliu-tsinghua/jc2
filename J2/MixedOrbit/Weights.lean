module

public import J2.MixedOrbit.System

/-! # Scaling the two angles and all three primitive polynomials together -/

@[expose] public section
noncomputable section
namespace J2.MixedOrbit
open Polynomial OuterFour

variable {K : Type*} [Field K] {H f g u v h N M T : K[X]} {z J r a b c d k w t : K}
variable {o i : Fixed K} {s : Family K} {m : Moving K} {p : K}

def Moving.scaled (m : Moving K) (l : K) : Moving K := ⟨l*m.b,l*m.d,l*m.k⟩

def Family.scaled (s : Family K) (l : K) : Family K :=
  ⟨s.outer.scaled l,s.inner.scaled l,l*s.time,C l*s.lin,C l*s.first,
    C (l^2)*s.rest,C (l^2)*s.second,C (l^3)*s.cubic,C (l^3)*s.third⟩

theorem weight_quad (s : Family K) (l z : K) :
    (s.scaled l).quad z = C (l^2)*s.quad z := by
  simp only [Family.quad,Family.scaled]
  ring

theorem last_scale (l p : K) (f u v h : K[X]) (j : ℕ) :
    (atRoot p (OuterFour.row f (C l*u) (C (l^2)*v) (C (l^3)*h) 3)).coeff j =
      l^3*(atRoot p (OuterFour.row f u v h 3)).coeff j := by
  have hr := row_scale f u v h 1 l 1 (by decide : 3 ≤ 3)
  simp [scale,Good.dilate,-map_pow] at hr
  rw [hr,atRoot,mul_comp,C_comp,coeff_C_mul]
  rfl

theorem Local.weight (g : Local z f u v h r a b c d k w) (l : K) :
    Local z f (C l*u) (C (l^2)*v) (C (l^3)*h) r a (l*b) c (l*d) (l*k) w := by
  have hq (j : ℕ) : quad z f (C l*u) (C (l^2)*v) j = l^2*quad z f u v j :=
    weight_row l f u v z (by decide : 2 ≤ 3) (6+j)
  have he (j : ℕ) : last z f (C l*u) (C (l^2)*v) (C (l^3)*h) j = l^3*last z f u v h j :=
    last_scale l z f u v h (3+j)
  refine ⟨g.head.weight l,fun j hj => by rw [last_scale,g.low j hj,mul_zero],?_,?_,?_,?_⟩
  all_goals simp only [hq,he]
  · linear_combination l^3*g.tail.zero
  · linear_combination l^3*g.tail.one
  · linear_combination l^3*g.tail.two
  linear_combination l^3*g.tail.three

theorem ChartAt.weight (g : ChartAt z p o m s) (l : K) :
    ChartAt z p o (m.scaled l) (s.scaled l) := by
  rw [ChartAt,weight_quad]
  exact Local.weight g l

theorem Equations.weight (g : Equations z o i s) (l : K) : Equations z o i (s.scaled l) := by
  refine ⟨?_,g.outer.weight l,g.inner.weight l,(natDegree_C_mul_le ..).trans g.dr,
    (natDegree_C_mul_le ..).trans g.dh,(natDegree_C_mul_le ..).trans g.dn,?_,?_,?_⟩
  · rw [Head,weight_quad]
    exact Truncation.weight g.basic l
  · rw [weight_quad]
    simpa [scale,Good.dilate,Family.scaled] using g.third.rescale 1 l 1
  · have he : Physical.tail (l*s.time) (lead z) (C l*s.lin) (C (l^3)*s.cubic) =
        C (l^3)*Physical.tail s.time (lead z) s.lin s.cubic := by
      simp only [Physical.tail,derivative_C_mul,map_mul,map_pow]
      ring
    simp only [Family.scaled,he]
    exact (natDegree_C_mul_le ..).trans g.tail
  simp only [Family.scaled,eval_mul,g.simple,mul_zero]

end J2.MixedOrbit
