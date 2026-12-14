module

public import J2.TwoTwentyEight.PairFactor

/-! # The quadratic factor left by two triple roots -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.Triple
open Polynomial Poles Residue TwoTwentyEight

variable {K : Type*} [Field K] [CharZero K] {P Q U W : Plane K}
    {f g M T : Polynomial K} {J z v a b : K}

private theorem relation (hm : M.Monic) (hd : M.natDegree = 2)
    (ht : T.natDegree = 2)
    (he : 5*derivative (span K)*M*T-span K*derivative M*T-4*span K*M*derivative T = 1) :
    M.eval 0^2 + M.eval 1^2 = 10*M.eval 0*M.eval 1 := by
  have h₀ := congrArg (eval 0) he
  have h₁ := congrArg (eval 1) he
  norm_num [span,derivative_mul,derivative_sub] at h₀ h₁
  have hr : (10*M.eval 0-M.eval 1)*T.eval 0 + M.eval 0*T.eval 1 = 0 := by
    obtain ⟨a,s,hM⟩ : ∃ a s, M = C a+C s*X+X^2 := by
      refine ⟨M.coeff 0,M.coeff 1,?_⟩
      have ha := hm.coeff_natDegree
      rw [hd] at ha
      simpa [Finset.sum_range_succ,ha] using M.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
    have hp : C (-5*a)*T+C (10*a-4*s)*(X^1*T)+C (9*s-3)*(X^2*T)+C 8*(X^3*T) +
        C (4*a)*(X^1*derivative T)+C (4*(s-a))*(X^2*derivative T)+
        C (4*(1-s))*(X^3*derivative T)-C 4*(X^4*derivative T) = 1 := by
      rw [span,hM] at he
      simp only [derivative_mul,derivative_sub,derivative_add,derivative_X,derivative_one,
        derivative_C,derivative_pow] at he
      norm_num [map_ofNat,map_mul,map_neg,map_sub] at he ⊢
      linear_combination he
    have h₂ := congrArg (fun p : Polynomial K => p.coeff 1) hp
    have h₃ := congrArg (fun p : Polynomial K => p.coeff 2) hp
    simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow_mul',coeff_derivative,coeff_one]
      at h₂ h₃
    have hsum := congrArg (eval 1) (T.as_sum_range_C_mul_X_pow' (n := 3) (by omega))
    norm_num [Finset.sum_range_succ] at hsum h₂ h₃
    rw [hM,hsum,← coeff_zero_eq_eval_zero T]
    norm_num
    linear_combination h₂ + h₃/3
  linear_combination 5*M.eval 0*M.eval 1*hr + (10*M.eval 0-M.eval 1)*M.eval 1*h₀ -
    M.eval 0^2*h₁

theorem constraint [IsAlgClosed K] (hm : PairFactor f M 3 2)
    (h : Face 5 7 4 3 8 P Q f J) (hs : ∀ t, t ≠ 0 → t ≠ 1 → f.rootMultiplicity t ≤ 1) :
    M.eval 0^2 + M.eval 1^2 = 10*M.eval 0*M.eval 1 := by
  obtain ⟨T,ht,he⟩ := hm.reduce h (by decide) hs
  apply relation hm.monic hm.degree (T := T) (by omega)
  norm_num at he
  linear_combination he

end J2.TwoFiftyTwo.Triple
