module

public import J2.TwoThirtyOne.Pair
public import J2.TwoTwentyEight.PairFactor

/-! # The cubic clock after extracting the two fourth powers -/

@[expose] public section
noncomputable section
namespace J2.TwoThirtyOne
open Polynomial Poles Residue

variable {K : Type*} [Field K] {P Q R : Plane K}
    {f g : Polynomial K} {J z : K} {M T : Polynomial K}

open TwoTwentyEight (span PairFactor pair_factor)

abbrev Mother (f M : Polynomial K) := PairFactor f M 4 1

theorem Quartics.factor (h : Quartics P Q f J) : ∃ M, Mother f M :=
  pair_factor h.toFace h.leftRoot h.rightRoot rfl

theorem Mother.clock [CharZero K] [IsAlgClosed K] (hm : Mother f M) (h : Quartics P Q f J) :
    ∃ T : Polynomial K, T.natDegree = 3 ∧
      5*derivative (span K)*M*T-span K*derivative M*T-3*span K*M*derivative T = 1 := by
  obtain ⟨T,ht,he⟩ := hm.reduce h.toFace (by decide) (by
    intro t h₀ h₁
    have hi := three_orders h.monic.ne_zero h₀ h₁ zero_ne_one
    rw [h.leftRoot,h.rightRoot,h.degree] at hi
    omega)
  refine ⟨T,by omega,?_⟩
  norm_num at he
  linear_combination he

variable [CharZero K]

private theorem compatibility {c : K} (hd : T.natDegree = 3)
    (he : 5*derivative (span K)*(X+C c)*T - span K*derivative (X+C c)*T -
      3*span K*(X+C c)*derivative T = 1) :
    7*c^4+14*c^3+6*c^2-c+1 = 0 := by
  have he' : C (-5*c)*T+C (10*c-4)*(X^1*T)+C 9*(X^2*T) +
      C (3*c)*(X^1*derivative T)+C (3-3*c)*(X^2*derivative T) -
      C 3*(X^3*derivative T) = 1 := by
    simp only [span,derivative_mul,derivative_sub,derivative_add,derivative_X,derivative_one,
      derivative_C] at he
    simp only [map_mul,map_sub,map_neg,map_ofNat]
    linear_combination he
  have h₀ := congrArg (fun p : Polynomial K => p.coeff 0) he'
  have h₁ := congrArg (fun p : Polynomial K => p.coeff 1) he'
  have h₂ := congrArg (fun p : Polynomial K => p.coeff 2) he'
  have h₃ := congrArg (fun p : Polynomial K => p.coeff 3) he'
  have h₄ := congrArg (fun p : Polynomial K => p.coeff 4) he'
  have ht : T.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow_mul',coeff_derivative,coeff_one]
    at h₀ h₁ h₂ h₃ h₄
  norm_num [ht] at h₀ h₁ h₂ h₃ h₄
  linear_combination -(7*c^4+14*c^3+6*c^2-c+1)*h₀ -
    c*(14*c^3+30*c^2+15*c-5)/4*h₁ - c^2*(2*c^2+5*c+5)/2*h₂ +
    c^3*(c+5)/4*h₃ - c^4*h₄

theorem Mother.distinct [IsAlgClosed K] (hm : Mother f M) (h : Quartics P Q f J) :
    M.eval 0 ^ 4 + M.eval 1 ^ 4 ≠ 0 := by
  obtain ⟨T,ht,he⟩ := hm.clock h
  intro hn
  let c := M.coeff 0
  have hx : M = X+C c := hm.monic.eq_X_add_C hm.degree
  rw [hx] at he hn
  rw [eval_add,eval_X,eval_C,zero_add,eval_add,eval_X,eval_C] at hn
  have hg := compatibility ht he
  have hz : (35:K) = 0 := by
    linear_combination (12*c^2+12*c+22)*hg + (-42*c^2-42*c+13)*hn
  exact (by norm_num : (35:K) ≠ 0) hz

theorem Mother.distinct_square [IsAlgClosed K] (hm : Mother f M) (h : Quartics P Q f J) :
    M.eval 0 ^ 2 + M.eval 1 ^ 2 ≠ 0 := by
  obtain ⟨T,ht,he⟩ := hm.clock h
  intro hn
  let c := M.coeff 0
  have hx : M = X+C c := hm.monic.eq_X_add_C hm.degree
  rw [hx] at he hn
  rw [eval_add,eval_X,eval_C,zero_add,eval_add,eval_X,eval_C] at hn
  have hg := compatibility ht he
  have hz : (13:K) = 0 := by
    linear_combination 4*hg + (-14*c^2-14*c+9)*hn
  exact (by norm_num : (13:K) ≠ 0) hz

end J2.TwoThirtyOne
