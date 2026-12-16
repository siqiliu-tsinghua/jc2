module

public import J2.FiveRows.Projective
public import J2.GD.Positive.Character

/-! # Nonvanishing of the companion quotient at every root of the cubic -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Fold Good IsLocalRing

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}
variable {O : ValuationSubring K} {x : K}
variable {M D S : K[X]}

theorem Sheet.theta (h : Sheet T f b) (he : ∀ k, D.coeff k = T 8 k 0) :
    GD.theta 18 8 (f^2) D = 2*X^11*f^3 := by
  ext k
  have hd := h.fd k 0 (by decide)
  simp only [Fold.row,Fold.coeffs,Nat.zero_add,Finset.sum_range_one,Nat.sub_zero] at hd
  rw [GD.theta_sum,← map_ofNat (C : K →+* K[X]) 2,mul_assoc,coeff_C_mul,
    coeff_X_pow_mul',mul_ite,mul_zero,← h.second,← hd]
  apply Finset.sum_congr rfl
  intro i _
  rw [he,h.first,jacWeight]
  push_cast
  ring

theorem theta_at_root [CharP K 199] (hf : f ≠ 0) (hf₀ : f.eval 0 ≠ 0)
    (ht : GD.theta 18 8 (f^2) (f^2*M) = 2*X^11*f^3) (hx : f.eval x = 0) :
    x ≠ 0 ∧ (derivative f).eval x ≠ 0 ∧ M.eval x ≠ 0 := by
  have hn : x ≠ 0 := fun he => hf₀ (he ▸ hx)
  have he : 20*X*M*derivative f - 8*X*f*derivative M = 2*X^11 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hf)
    norm_num [GD.theta_eq,derivative_mul,derivative_pow] at ht
    rw [map_ofNat] at ht
    linear_combination ht
  have ha := congrArg (fun p : K[X] => p.eval x) he
  simp only [eval_sub,eval_mul,eval_ofNat,eval_X,eval_pow,hx,mul_zero,zero_mul,sub_zero] at ha
  have hg : 20*x*M.eval x*(derivative f).eval x ≠ 0 :=
    ha.trans_ne (mul_ne_zero (by exact_mod_cast nonzero_nat (K := K) (n := 2) (by decide))
      (pow_ne_zero _ hn))
  exact ⟨hn,right_ne_zero_of_mul hg,right_ne_zero_of_mul (left_ne_zero_of_mul hg)⟩

theorem fifth_value [CharP K 199] (hf : f ≠ 0) (hf₀ : f.eval 0 ≠ 0)
    (ht : GD.theta 18 8 (f^2) (f^2*M) = 2*X^11*f^3)
    (hd : f ∣ 8*(X^6*M)^2*derivative f^2*S) (hx : f.eval x = 0) :
    S.eval x = 0 := by
  obtain ⟨hn,hg,hm⟩ := theta_at_root hf hf₀ ht hx
  obtain ⟨W,hw⟩ := hd
  have he := congrArg (fun p : K[X] => p.eval x) hw
  have h8 : (8:K) ≠ 0 := by simpa using nonzero_nat (K := K) (n := 8) (by decide)
  simpa [hx,hn,hg,hm,h8] using he

end J2.FiveRows
