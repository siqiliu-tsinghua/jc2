module

public import J2.DoubleSeven.Remainder

/-! # First and second transport equations for the cleared quotient -/

@[expose] public section
noncomputable section
namespace J2.DoubleSeven
open Polynomial Poles
open Residue hiding line

variable {K : Type*} [Field K] [CharZero K]
    {A B a b D E F G H W V : K[X]} {u w c m s J ε z : K}
    {P Q R Z S : Plane K} {i j k : ℕ}

open TwoTwentyEight

def tangent (F G : K[X]) (u w : K) :=
  X*G-2*(C u+C w*X^2)*shift F+C w*X^2*F

def normal (F G H V : K[X]) (u w : K) :=
  3*(2*X*H-2*(C u+C w*X^2)*shift G)-3*V*shift F+X*derivative V*F

namespace Variation

variable (v : Variation A B a b D E u w J) (r : Remainders A B a b D E F G H)

include v r
omit [CharZero K] in
theorem tangent_bound : (tangent F G u w).natDegree ≤ 0 := by
  let R := A*F-X^7*B
  let S := A*G+a*F-X^7*b
  have he : A*tangent F G u w = X*S-2*(C u+C w*X^2)*shift R+3*C w*X^2*R := by
    unfold R S tangent shift GD.radial
    rw [map_sub,derivative_mul,derivative_mul,derivative_pow,derivative_X]
    norm_num [map_ofNat]
    linear_combination -X*F*v.first+X^8*v.other
  have hd : (A*tangent F G u w).natDegree ≤ 14 := by
    have hr : R.natDegree ≤ 12 := r.zero
    have hs := (shift_le R).trans hr
    have ht : S.natDegree ≤ 13 := r.one
    rw [he]
    compute_degree; omega
  by_cases ht : tangent F G u w = 0
  · simp [ht]
  rw [natDegree_mul (ne_zero_of_natDegree_gt (by rw [v.deg]; decide : 0 < A.natDegree))
    ht,v.deg] at hd
  omega

omit [CharZero K] in
theorem residual_bound :
    (A*(2*X*H-2*(C u+C w*X^2)*shift G)+X*correction u w 1 a D*F-
      X^8*correction u w 2 b E).natDegree ≤ 15 := by
  let S := A*G+a*F-X^7*b
  let T := A*H+a*G+D*F-X^7*E
  have he : A*(2*X*H-2*(C u+C w*X^2)*shift G)+X*correction u w 1 a D*F-
      X^8*correction u w 2 b E =
    2*X*T-2*(C u+C w*X^2)*shift S+2*C w*X^2*S-a*tangent F G u w := by
    unfold S T tangent shift GD.radial correction
    simp only [map_sub,derivative_add,derivative_mul,derivative_pow,derivative_X]
    norm_num [map_ofNat]
    linear_combination -X*G*v.first
  rw [he]
  have hr : S.natDegree ≤ 13 := r.one
  have hs := (shift_le S).trans hr
  have ht : T.natDegree ≤ 14 := r.two
  have hl := v.tangent_bound r
  have ha := v.degA₁
  compute_degree; omega

theorem normal_bound (hf : F.natDegree ≤ 14) : ∃ V : K[X], V.natDegree ≤ 3 ∧
    (normal F G H V u w).natDegree ≤ 1 := by
  obtain ⟨V,s,hv,h₁,h₂⟩ := v.shape
  let R := A*F-X^7*B
  let T := A*(2*X*H-2*(C u+C w*X^2)*shift G)+X*correction u w 1 a D*F-
    X^8*correction u w 2 b E
  have he : A*normal F G H V u w =
      3*T-3*V*shift R+3*X*derivative V*R-X*C s*F := by
    unfold normal T R shift GD.radial
    rw [map_sub,derivative_mul,derivative_mul,derivative_pow,derivative_X]
    norm_num [map_ofNat]
    linear_combination -X*F*h₁+3*X^8*h₂
  have hd : (A*normal F G H V u w).natDegree ≤ 15 := by
    have hr : R.natDegree ≤ 12 := r.zero
    have hs := (shift_le R).trans hr
    have ht : T.natDegree ≤ 15 := v.residual_bound r
    have hu := natDegree_derivative_le V
    rw [he]
    compute_degree; omega
  refine ⟨V,hv,?_⟩
  by_cases ht : normal F G H V u w = 0
  · simp [ht]
  rw [natDegree_mul (ne_zero_of_natDegree_gt (by rw [v.deg]; decide : 0 < A.natDegree))
    ht,v.deg] at hd
  omega

end Variation

end J2.DoubleSeven
