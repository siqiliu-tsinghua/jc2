module

public import J2.FourFive.Integrals
public import J2.Coefficients.Peak

/-! # The two integral identities force a nonzero quadratic term -/

@[expose] public section
noncomputable section
namespace J2.FourFive
open Polynomial

variable {K : Type*} [Field K] [CharZero K] {F : Form K} {G : Polynomial K} {j : K}

namespace Rows
variable (w : Rows F G j)
include w

theorem topI :
    5*F.p.coeff 2^3-40*F.p.coeff 2*F.r.coeff 4-20*F.q.coeff 3^2 = 0 := by
  have p := peak F.pd
  have q := peak F.qd
  have r := peak F.rd
  have f := peak (derivative_eq_zero.mp w.df).le
  have g := peak (derivative_eq_zero.mp w.dg).le
  have h := peak (derivative_eq_zero.mp w.dh).le
  let n := fun i => Peak.nat (K := K) i
  have hh := ((((((((n 3).mul f).mul (p.pow 2)).up (m := 6) (by decide)).sub
    ((h.mul p).up (by decide))).add ((n 5).mul (p.pow 3))).sub
    (((n 40).mul p).mul r)).sub (((n 16).mul g).mul q |>.up (by decide))).sub
    ((n 20).mul (q.pow 2)) |>.sub (((n 24).mul f).mul r |>.up (by decide))
  have ht := hh.coeff
  norm_num at ht
  have hz := coeff_eq_zero_of_natDegree_lt (show
    (firstIntegral F.p F.q F.r F.f F.g F.h).natDegree < 6 by rw [derivative_eq_zero.mp w.first]; decide)
  norm_num [firstIntegral] at hz
  exact ht.symm.trans hz

theorem topK :
    7*(15*F.p.coeff 2^2*F.q.coeff 3-40*F.q.coeff 3*F.r.coeff 4) = 16*j := by
  have p := peak F.pd
  have q := peak F.qd
  have r := peak F.rd
  have f := peak (derivative_eq_zero.mp w.df).le
  have g := peak (derivative_eq_zero.mp w.dg).le
  have h := peak (derivative_eq_zero.mp w.dh).le
  let n := fun i => Peak.nat (K := K) i
  have t₁ := ((((n 6).mul f).mul p).mul q |>.up (m := 7) (by decide)).add
    ((((n 4).mul g).mul (p.pow 2)).up (by decide))
  have t₂ := (t₁.add (((n 15).mul (p.pow 2)).mul q)).sub ((h.mul q).up (by decide))
  have ht := ((t₂.sub (((n 40).mul q).mul r)).sub
    ((((n 16).mul g).mul r).up (by decide))).coeff
  norm_num at ht
  have he := congrArg (fun h : Polynomial K => h.coeff 6) w.second
  simp only [coeff_derivative] at he
  norm_num [secondIntegral,coeff_add,coeff_mul_X_pow',coeff_ofNat_mul,
    coeff_C_mul] at he
  linear_combination he - 7*ht

theorem p_nonzero (hj : j ≠ 0) : F.p.coeff 2 ≠ 0 := by
  intro hz
  have h₁ := w.topI
  have h₂ := w.topK
  rw [hz] at h₁ h₂
  have hq : F.q.coeff 3 = 0 := by
    by_contra hh
    apply pow_ne_zero 2 hh
    linear_combination -h₁ / 20
  rw [hq] at h₂
  apply hj
  linear_combination -h₂ / 16

end Rows
end J2.FourFive
