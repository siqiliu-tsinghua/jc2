module

public import J2.FourHundred.AxisRoot

/-! # Writing the reversed second row as a series in the cubic root -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial GD

variable {K : Type*} [Field K] {s : Law K} {p q w v f g r t u : K[X]}
    {m n i j k : ℕ} {a b c d e : K}

theorem compose_order (h : X^n ∣ f) (v : K[X]) :
    X^(3*n) ∣ f.comp (X^3*v) := by
  obtain ⟨r,rfl⟩ := h
  rw [mul_comp,pow_comp,X_comp,mul_pow,pow_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

structure Series (s : Law K) (p q w v f : K[X]) : Prop extends Reversed s p q where
  root : Jet 1 3 24 p w
  inverse : Agree 24 (w*v) 1
  base : v.eval 0 = 1
  unit : f.eval 0 = 1
  shape : Agree 24 q (w^5*f.comp (X^3*v))

theorem Reversed.series [CharZero K] (h : Reversed s p q) :
    ∃ w v f, Series s p q w v f := by
  obtain ⟨w,hw⟩ := jet_exists 1 24 (by decide : 0 < 3) h.first
  obtain ⟨v,hv,hi⟩ := inv_mod hw.value 23
  obtain ⟨f,hf,hd⟩ := s.lift 7
  refine ⟨w,v,f,h,hw,hi,hv,hf,Law.unique h.eqn ?_ (by simp) h.second
    (by simp [hw.value,hf])⟩
  have h₁ : Agree 24 (X^3) (w*(X^3*v)) := by
    rw [mul_left_comm w]
    simpa only [mul_one] using (Agree.refl (X^3)).mul hi.symm
  have h₂ : Agree 24 p (w^3) := Agree.symm (by simpa only [Agree,pow_one] using hw.agree)
  refine (s.congr _ h₁ h₂).dvd ?_
  rw [s.transform]
  apply dvd_mul_of_dvd_right
  simpa only [Law.form,sub_comp,mul_comp,pow_comp,C_comp,X_comp,one_comp] using
    compose_order hd v

theorem Hole.missing (h : Hole k p q) (hp : p.eval 0 = 1)
    (he : Agree 24 q (p*t)) (hl : k < 24) : t.coeff k = 0 := by
  obtain ⟨r,hd,hr⟩ := h
  have hx := (he.symm.lower (show k+1 ≤ 24 by omega)).trans hr
  unfold Agree at hx
  rw [← mul_sub,xpow_cancel (hp.trans_ne one_ne_zero)] at hx
  exact (Agree.coeff hx (Nat.lt_succ_self k)).trans (coeff_eq_zero_of_natDegree_lt hd)

theorem composed_step (g t : K[X]) :
    g*t.comp (X^3*v) = C (t.coeff 0)*g+X^3*(g*v*t.divX.comp (X^3*v)) := by
  conv_lhs => arg 2; arg 1; rw [← X_mul_divX_add t]
  rw [add_comp,mul_comp,X_comp,C_comp]
  ring

theorem projected (hi : Agree 24 (w*v) 1) (g : K[X]) (m : ℕ) :
    Agree 24 (w^(m+1)*g.comp (X^3*v))
      (C (g.coeff 0)*w^(m+1)+X^3*(w^m*g.divX.comp (X^3*v))) := by
  rw [composed_step]
  apply (Agree.refl _).add
  apply (Agree.refl _).mul
  rw [pow_succ, mul_assoc (w^m)]
  exact Agree.mul (by simpa using (Agree.refl (w^m)).mul hi) (Agree.refl _)

end J2.FourHundred.Axis
