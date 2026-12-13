module

public import J2.OneNinetySix.Scale
public import J2.GD.Positive.Character

/-! # Eight coefficients of the clock on the leading face -/

@[expose] public section
noncomputable section
namespace J2.OneNinetySix
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {c d t D E J : K}

structure Head (a b z r s u v w J : K) : Prop where
  first : 4*r - 7*a = 0
  second : 8*s - 3*a*r - 14*b = 0
  third : 12*u + a*s - 10*b*r - 21*z = 0
  fourth : 16*v + 5*a*u - 6*b*s - 17*z*r = 0
  fifth : 20*w + 9*a*v - 2*b*u - 13*z*s = 0
  sixth : 13*a*w + 2*b*v - 9*z*u = 0
  seventh : 6*b*w - 5*z*v = 0
  last : z*w = J

theorem Table.clock (g : Table P Q c d t D E J) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), ((7:K)*j - 4*((n-j:ℕ):K))*entry P 0 j*entry Q 0 (n-j)) =
      if n = 3 then -J else 0 := by
  have he : GD.theta 7 4 (border P) (border Q) = C (-J)*X^3 := by
    unfold GD.theta GD.radial
    norm_num
    linear_combination -X*g.angular
  have hh := GD.theta_sum 7 4 (border P) (border Q) n
  rw [he,coeff_C_mul_X_pow] at hh
  simpa only [border_coeff,entry,Nat.cast_ofNat] using hh.symm

set_option maxHeartbeats 1200000 in
theorem MonicPair.head (g : MonicPair P Q c d t D E J) :
    Head (entry P 0 3) (entry P 0 2) (entry P 0 1)
      (entry Q 0 6) (entry Q 0 5) (entry Q 0 4) (entry Q 0 3) (entry Q 0 2) J := by
  have hp (j : ℕ) (h : 4 < j) : entry P 0 j = 0 := g.left.off (by omega)
  have hq (j : ℕ) (h : 7 < j) : entry Q 0 j = 0 := g.right.off (by omega)
  have h₀ : entry P 0 0 = 0 := g.left.bottom (by decide)
  have h₁ : entry Q 0 0 = 0 := g.right.bottom (by decide)
  have h₂ : entry Q 0 1 = 0 := g.right.bottom (by decide)
  constructor
  · have he := g.clock 10
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,h₀,h₁,h₂] at he
    linear_combination he
  · have he := g.clock 9
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,h₀,h₁,h₂] at he
    linear_combination he
  · have he := g.clock 8
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,h₀,h₁,h₂] at he
    linear_combination he
  · have he := g.clock 7
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,h₀,h₁,h₂] at he
    linear_combination he
  · have he := g.clock 6
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,h₀,h₁,h₂] at he
    linear_combination he
  · have he := g.clock 5
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,h₀,h₁,h₂] at he
    linear_combination he
  · have he := g.clock 4
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,h₀,h₁,h₂] at he
    linear_combination he
  · have he := g.clock 3
    norm_num [Finset.sum_range_succ,hp,hq,g.p,g.q,h₀,h₁,h₂] at he
    exact he

end J2.OneNinetySix
