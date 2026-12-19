module

public import J2.ThreeEightyFour.QuinticModel

/-! # Short linear masks using the order of the variation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow Good

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {t u p q r s : K[X]} {n : ℕ} {a d : K}

variable [CharP K 43]

omit [CharP K 43] in
theorem Range.low (h : Range i n p) : X^((n+2)/3) ∣ p := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  by_contra he
  have := (h j he).1
  omega

/-- The initial zeros of the variation pay for the additional precision
needed when the mask is multiplied by the leading root. -/
theorem lift_mask {k l : ℕ} (ht : t.coeff 0 = 1) (hp : X^l ∣ p)
    (ha : GD.Agree i (t^5) f) (hb : GD.Agree k p (5*t^4*r))
    (hl : l ≤ k) (hk : k ≤ i+l) : GD.Agree k (t*p) (5*f*r) := by
  have hr : X^l ∣ r := by
    apply (GD.xpow_cancel (f := 5*t^4) ?_).mp
    · exact (hb.symm.lower hl).dvd hp
    · rw [eval_mul,eval_pow,← coeff_zero_eq_eval_zero (p := t),ht]
      have hn := Good.natCast_nonzero (K := K) (p := 43) (by decide : 0 < 5) (by decide)
      simpa using hn
  apply ((GD.Agree.refl t).mul hb).trans
  have he : X^(i+l) ∣ (t^5-f)*r := by
    rw [pow_add]
    exact mul_dvd_mul ha hr
  have hx := dvd_mul_of_dvd_right ((pow_dvd_pow X hk).trans he) (5:K[X])
  unfold GD.Agree
  convert hx using 1
  ring

theorem Layer.short (l : Layer n f G t u p q r s) (h : Profile f G t u) :
    GD.Agree (depth 1 n) (t*p) (5*f*r) ∧ GD.Agree (depth 2 n) (2*u*p) (5*f*s) := by
  have hp := Range.low l.sp
  refine ⟨lift_mask h.t0 hp h.first l.first (by unfold depth; omega) (by unfold depth; omega),?_⟩
  have hh := lift_mask h.u0 (dvd_mul_of_dvd_right hp (2*f)) h.second l.second
    (by unfold depth; omega) (by unfold depth; omega)
  apply (GD.xpow_cancel (f := f) ?_).mp
  · unfold GD.Agree at hh
    convert hh using 1
    ring
  · rw [← coeff_zero_eq_eval_zero,h.f0]
    exact one_ne_zero

end J2.ThreeEightyFour.Quintic
