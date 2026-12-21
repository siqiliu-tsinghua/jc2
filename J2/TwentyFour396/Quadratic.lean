module

public import J2.TwentyFour396.Boundary

/-! # Reading the five degree bounds and the two contacts at the zero site -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial

variable {K : Type*} [Field K] {a r : ℕ → K[X]} {b h d l v D : K}

def joint (b : K) : K[X] := 1 + C (1+b)*X + C b*X^2

def shift (d l v : K) : K[X] := C v*X+C l*X^2+C d*X^3

/-- Coefficients of the root after multiplying its i-th coefficient by
ε^(3i-7). Translation acts as it does on a Laurent series of order three. -/
structure Quadratic (a : ℕ → K[X]) (b d l v : K) : Prop where
  top : a 0 = joint b
  one : (a 1 + 3*shift d l v*joint b).natDegree ≤ 2
  two : (a 2 + 2*shift d l v*a 1 + 3*shift d l v^2*joint b).natDegree ≤ 2
  three : (a 3 + shift d l v*a 2 + shift d l v^2*a 1 + shift d l v^3*joint b).natDegree ≤ 2
  four : (a 4).natDegree ≤ 2
  five : (a 5 - shift d l v*a 4).natDegree ≤ 2

/-- At the zero site the unscaled coefficients begin with
ε⁷ J, ε⁴ a₁ and ε a₂. The site moves by hT + DT². -/
structure Contact (a : ℕ → K[X]) (b h D : K) : Prop where
  one : (a 1).eval (-1) = (1-b)*h
  two : -(a 2).eval (-1) + h*((derivative (a 1)).eval (-1)-4*(a 1).eval (-1)) +
    D*(b-1)+h^2*(7-8*b) = 0

namespace Quadratic

private theorem read {p : K[X]} (hp : p.natDegree ≤ 2) :
    p.eval (-1) = p.coeff 0-p.coeff 1+p.coeff 2 ∧
    (derivative p).eval (-1) = 2*p.coeff 0-p.coeff 1-2*p.eval (-1) := by
  have he := p.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
  norm_num [Finset.sum_range_succ] at he
  have hd := congrArg (fun q : K[X] => (derivative q).eval (-1)) he
  have hv := congrArg (fun q : K[X] => q.eval (-1)) he
  norm_num [derivative_mul] at hd hv
  constructor
  · linear_combination hv
  · linear_combination hd + 2*hv

private theorem times (p q : K[X]) (n : ℕ) :
    (p*q).coeff n = ∑ j ∈ Finset.range (n+1), p.coeff j * q.coeff (n-j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => p.coeff j*q.coeff k)]

private theorem first (g : Quadratic a b d l v) (e : Contact a b h D) :
    (a 1).coeff 0-(a 1).coeff 1+(a 1).coeff 2+3*(l+b*v)+(b-1)*h = 0 ∧
    (derivative (a 1)).eval (-1) = 2*(a 1).coeff 0-(a 1).coeff 1-3*v-2*(1-b)*h -
      3*(1-b)*(-v+l-d) := by
  obtain ⟨hu,hw⟩ := read g.one
  norm_num [derivative_mul,shift,joint,e.one,times,Finset.sum_range_succ,coeff_X,coeff_C,coeff_one] at hu hw
  constructor
  · linear_combination -hu
  · linear_combination hw

private theorem second (g : Quadratic a b d l v) (e : Contact a b h D) :
    (a 2).eval (-1) + 2*(-v+l-d)*(1-b)*h =
    (a 2).coeff 0-(a 2).coeff 1+(a 2).coeff 2+
      2*(l*(a 1).coeff 0+v*((a 1).coeff 1-(a 1).coeff 0))+3*v^2 := by
  have hu := (read g.two).1
  norm_num [shift,joint,e.one,sq,times,Finset.sum_range_succ,coeff_X,coeff_C] at hu
  linear_combination hu

private theorem cubic {p : K[X]} (hp : p.natDegree ≤ 2) : p.coeff 3 = 0 :=
  coeff_eq_zero_of_natDegree_lt (by omega)

set_option maxHeartbeats 1300000 in
theorem boundary (g : Quadratic a b d l v) (e : Contact a b h D)
    (hc : d^2*(l+v) = l*(d*(h-2*l)+D))
    (hr : ∀ i n, i ≤ 5 → n ≤ 3 → (r n).coeff i = (a i).coeff n) :
    Boundary r b h d l v := by
  have ha := g.first e
  have ht := e.two
  rw [e.one] at ht
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    repeat rw [hr _ _ (by decide) (by decide)]
  · linear_combination (b-1)*hc+l*(ht-h*ha.2+g.second e)
  · exact ha.1
  · have he := cubic g.one
    norm_num [shift,joint,times,Finset.sum_range_succ,coeff_X,coeff_C,coeff_one] at he
    linear_combination he
  · have he := cubic g.two
    norm_num [shift,joint,sq,times,Finset.sum_range_succ,coeff_X,coeff_C,coeff_one] at he
    linear_combination he
  · have he := cubic g.three
    norm_num [shift,joint,pow_three,sq,times,Finset.sum_range_succ,coeff_X,coeff_C,coeff_one] at he
    linear_combination he
  · exact cubic g.four
  · have he := cubic g.five
    norm_num [shift,times,Finset.sum_range_succ,coeff_X,coeff_C,coeff_one] at he
    linear_combination he

end Quadratic

end J2.TwentyFour396
