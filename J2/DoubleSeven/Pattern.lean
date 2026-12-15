module

public import J2.DoubleSeven.Functional
public import J2.DoubleSeven.Coupled

/-! # Changing from the endpoint scale to the nonzero exterior slope -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial

variable {K : Type*} [Field K] {F G H : K[X]}
    {c d h u v w r s l t R S U V q : K}
open TwoTwentyEight
variable {a j r' s' e : K} {p : K[X]} {i m n : ℕ}

namespace Extra

theorem as_cubic (hp : p.Monic) (hd : p.natDegree = 3) (c : K) :
    ∃ u v w : K, p = cubic c u v w := by
  let u := p.coeff 2-3*(c-1)
  let v := p.coeff 1-3*(c-1)^2-2*u*(c-1)
  let w := p.coeff 0-(c-1)^3-u*(c-1)^2-v*(c-1)
  have he := hp.coeff_natDegree
  rw [hd] at he
  have ha : p = C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2+X^3 := by
    simpa [Finset.sum_range_succ,he] using p.as_sum_range_C_mul_X_pow' (n := 4) (by omega)
  refine ⟨u,v,w,?_⟩
  conv_lhs => rw [ha]
  simp only [cubic,w,v,u,map_sub,map_pow,map_mul,map_one,map_ofNat]
  ring

def first (c d h : K) := chord d h + delta c*span K
def base₃ (S V q t : K) := chord S V+(C q+C t*X)*span K

structure Pattern (F G H : K[X]) (a c d h R U l S V q t : K) : Prop where
  one : F = C a * first c d h
  two : G = F^2+C a^2*quad.panel₂ R U l
  three : H = 3*F*G-2*F^3+C a^3*base₃ S V q t

theorem rescale (s₀ : Panels F G H (a*d) h r s u v (e*(c-1)) e l q t) (he : d*e = 1) :
    Pattern F G H a c d (d*h) (d^2*(r-1)) (d^2*h^2*(u-1)) (d^2*l)
      (d^3*(s-3*r+2)) (d^3*h^3*(v-3*u+2)) (d^3*q) (d^3*t) := by
  obtain ⟨h₁,h₂,h₃⟩ := s₀
  constructor
  · rw [h₁]
    simp only [first,panel,chord,delta,map_mul,map_one,map_sub]
    have hde : C d*C e = (1:K[X]) := by rw [← map_mul,he,map_one]
    linear_combination C a*(X+C c-1)*span K*hde
  · simp only [var₂,panel,chord,quad.panel₂,map_mul,map_pow,map_one,map_sub,map_zero] at h₂ ⊢
    linear_combination h₂
  · simp only [var₃,panel,chord,base₃,map_add,map_mul,map_pow,map_sub,map_ofNat] at h₃ ⊢
    linear_combination h₃

theorem scaled (s₀ : Panels F G H j h r s u v (e*(c-1)) e l q t) (ha : a = j*e)
    (hd : j = a*d) (hn : a ≠ 0) :
    Pattern F G H a c d (d*h) (d^2*(r-1)) (d^2*h^2*(u-1)) (d^2*l)
      (d^3*(s-3*r+2)) (d^3*h^3*(v-3*u+2)) (d^3*q) (d^3*t) := by
  subst j
  exact rescale s₀ (mul_left_cancel₀ hn (by rw [← mul_assoc,← ha,mul_one]))

end Extra

end J2.DoubleSeven
