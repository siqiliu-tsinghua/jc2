module

public import J2.SevenPairs.Reverse
public import J2.Good.Balance
public import J2.Good.Orders

/-! # An integral identity at the four points outside the main fibre -/

@[expose] public section
noncomputable section
namespace J2.SevenPairs
open Polynomial Good GD IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K}
  {f g l r p : K[X]} {F G L R : Polynomial (ResidueField A)} {a b c d t u v z : K}
  {i j k m n q : ℕ}

variable [CharZero K]

theorem Model.coprime (h : Model f g) (hb : Balance 3 2 17 f g l) [IsAlgClosed K] :
    IsCoprime l g := by
  obtain ⟨c,hc,he⟩ := h.source
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro x
  change l.eval x ≠ 0 ∨ g.eval x ≠ 0
  by_cases hx : x = 0
  · right
    rw [hx,← coeff_zero_eq_eval_zero,h.g0]
    exact one_ne_zero
  by_contra! hn
  have hv := congrArg (eval x) hb.first
  simp only [eval_mul,eval_sub,eval_natCast,eval_pow,hn.1,hn.2,mul_zero] at hv
  have hf : f.eval x = 0 := by simpa using hv
  rw [theta_eq] at he
  have hh := congrArg (eval x) he
  simp only [eval_mul,eval_sub,eval_X,eval_C,eval_pow,hf,hn.2,mul_zero,zero_mul,sub_zero] at hh
  exact mul_ne_zero hc (pow_ne_zero _ hx) hh.symm

/-- This relation must be divided by the square of the second column
before reducing. It rules out an isolated simple zero of the auxiliary
polynomial even when the differential equation loses its source. -/
theorem Model.auxiliary (h : Model f g) (hb : Balance 3 2 17 f g l) [IsAlgClosed K] :
    l ∣ (X*derivative l)^2-(17:K[X])^2*f := by
  have h₁ := hb.first
  have h₂ := hb.second
  norm_num [bracket] at h₁ h₂
  have hu : g*(X*derivative l)-17*f^2 = (2*X*derivative g-17*g)*l := by
    linear_combination h₂
  apply (h.coprime hb).pow_right (n := 2) |>.dvd_of_dvd_mul_left
  refine ⟨(2*X*derivative g-17*g)*(g*(X*derivative l)+17*f^2)+
    17*f*(3*(X*derivative f*g)-2*(f*(X*derivative g))),?_⟩
  linear_combination (g*(X*derivative l)+17*f^2)*hu + 17*f*h₁

end J2.SevenPairs
