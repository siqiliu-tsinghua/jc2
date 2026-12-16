module

public import J2.TwentyFold.Rows

/-! # The vanishing residue of the primitive in the quadratic quotient -/

@[expose] public section
noncomputable section
namespace J2.TwentyFold
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q U V : Plane K} {A B H D E F G R T W Z L : K[X]}
    {a b c d e j u v z w : K} {i k l m n : ℕ}
local notation "∂" => Polynomial.derivative

/-- Cleared power sums of the roots of Aw²+Bw+H. They satisfy the
Newton recurrence even when the two roots coalesce. -/
def n2 (A B H : K[X]) := B^2-2*A*H
def n3 (A B H : K[X]) := 3*A*B*H-B^3
def n4 (A B H : K[X]) := 2*A^2*H^2-4*A*B^2*H+B^4
def n5 (A B H : K[X]) := -5*A^2*B*H^2+5*A*B^3*H-B^5

/-- Sixty times the trace of the primitive of P Q_w, with denominator A⁴. -/
def primitive (A B H D E F : K[X]) :=
  -10*A^2*B*F*(6*A*H-B^2) - 10*A*E*(6*A^2*H^2-6*A*B^2*H+B^4) +
    3*B*D*(30*A^2*H^2-20*A*B^2*H+3*B^4)

def tail (A B H : K[X]) (j b a d : K) :=
  30*C d*A^3*n2 A B H+20*C a*A^2*n3 A B H+15*C b*A*n4 A B H+12*(C j*X)*n5 A B H

open IntegralAxis

set_option maxHeartbeats 1200000 in
theorem Rows.trace (h : Rows A B H D E F G j b a d e) (hz : ∂ Z = H*∂ G) :
    br 1 4 A (primitive A B H D E F + 120*A^4*Z) =
      60*C e*A^4*B-tail A B H j b a d := by
  simp only [br,primitive,tail,n2,n3,n4,n5,map_add,map_sub,derivative_mul,
    derivative_pow,derivative_ofNat,derivative_neg,Nat.cast_one,Nat.cast_ofNat]
  norm_num [map_ofNat]
  rw [hz]
  linear_combination 60*A^4*B*h.constant - 30*A^3*(B^2-2*A*H)*h.linear -
    20*A^2*(3*A*B*H-B^3)*h.square - 15*A*(2*A^2*H^2-4*A*B^2*H+B^4)*h.cubic -
    12*(-5*A^2*B*H^2+5*A*B^3*H-B^5)*h.quartic

variable [CharZero K]

theorem integral (F : K[X]) : ∃ Z, ∂ Z = F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨R,rfl⟩ := hp
    obtain ⟨S,rfl⟩ := hq
    exact ⟨R+S,map_add ..⟩
  | monomial n a =>
    refine ⟨monomial (n+1) (a/↑(n+1:ℕ)),?_⟩
    rw [derivative_monomial,div_mul_cancel₀ _ (by norm_cast),Nat.add_sub_cancel]

theorem Sizes.drop (s : Sizes A B H D E F) (h : Rows A B H D E F G j b a d e)
    (he : e ≠ 0) : B.natDegree ≤ 12 := by
  have hh := s.lower h
  obtain ⟨ha,hb,_,_,_,_⟩ := s
  have ht : (tail A B H j b a d).natDegree ≤ 68 := by
    unfold tail n2 n3 n4 n5
    compute_degree!
    omega
  by_contra! hx
  have hn : A ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < A.natDegree)
  have hu : (60*C e*A^4*B).natDegree = 69 := by
    rw [mul_assoc,mul_assoc,← map_ofNat C,natDegree_C_mul (by norm_num),natDegree_C_mul he,
      natDegree_mul (pow_ne_zero _ hn) (ne_zero_of_natDegree_gt hx),natDegree_pow]
    omega
  obtain ⟨Z,hz⟩ := integral (H*∂ G)
  let U := primitive A B H D E F + 120*A^4*Z
  have hv : (br 1 4 A U).natDegree = 69 := by
    rw [show U = primitive A B H D E F + 120*A^4*Z from rfl,h.trace hz,natDegree_sub_eq_left_of_natDegree_lt (by omega),hu]
  have hm : U ≠ 0 := by intro h₀; rw [h₀] at hv; simp [br] at hv
  by_cases hd : 4*A.natDegree = 1*U.natDegree
  · have hz : (GD.theta 4 1 A U).coeff (A.natDegree+U.natDegree) = 0 := by
      rw [GD.theta_top]
      push_cast
      rw [ha,show U.natDegree = 56 by omega]
      norm_num
    have hd' : br 1 4 A U ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < (br 1 4 A U).natDegree)
    have hn' : X*br 1 4 A U ≠ 0 := mul_ne_zero X_ne_zero hd'
    apply leadingCoeff_ne_zero.mpr hn'
    rw [← coeff_natDegree,natDegree_X_mul hd',show (br 1 4 A U).natDegree+1 =
        A.natDegree+U.natDegree by omega,br_theta,coeff_neg,hz,neg_zero]
  have := br_degree hn hm hd
  omega

end J2.TwentyFold
