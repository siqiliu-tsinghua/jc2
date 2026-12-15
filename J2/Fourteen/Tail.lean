module

public import J2.Fourteen.Stem
public import J2.Fourteen.Back

/-! # Recover the discarded coefficients of the seventh power from the GD operator -/

@[expose] public section
noncomputable section
namespace J2.Fourteen
open Polynomial GD

variable {K : Type*} [Field K] {f g w p R Z W : K[X]}
    {κ J u v a b c d μ : K} {i j k m n : ℕ}

theorem same_grad (h : Agree n f g) : Agree n (grad f) (grad g) :=
  (Agree.refl X).mul (((Agree.refl _).mul h).sub h.radial)

theorem same_back (h : Agree n f g) : Agree n (back v m f) (back v m g) :=
  (Agree.refl _).mul (((Agree.refl _).mul (((Agree.refl _).mul h).sub h.radial)).sub
    ((Agree.refl _).mul h))

theorem same_rows (h : Agree n f g) :
    Agree n (checkRows f (back v 4 f) Z v c d) (checkRows g (back v 4 g) Z v c d) := by
  have hp := same_back (v := v) (m := 4) h
  exact ((((Agree.refl _).mul h).mul (((((Agree.refl Z).add
    (same_back hp)).add ((Agree.refl _).mul (same_grad hp))).add
      ((Agree.refl _).mul (same_grad h))).add
        ((Agree.refl _).mul (same_grad (same_grad h))))).sub
    ((Agree.refl _).mul ((hp.add ((Agree.refl _).mul (same_grad h))).pow 2)))

theorem same_theta (h : Agree n f g) (W : K[X]) :
    Agree n (theta 7 4 f W) (theta 7 4 g W) :=
  ((Agree.refl _).mul (h.radial.mul (.refl W))).sub ((Agree.refl _).mul (h.mul (.refl _)))

def remainder (w R : K[X]) := 7*R*GD.radial w-w*(19*R+GD.radial R)

theorem shift_tail (w R : K[X]) :
    theta 7 4 (w^4) (X^19*R) = X^19*(4*w^3*remainder w R) := by
  rw [remainder,theta_eq,derivative_pow,derivative_mul,derivative_X_pow]
  simp only [GD.radial]
  norm_num [map_ofNat]
  ring

variable [CharZero K]

theorem Packet.tail (h : Packet f W Z v c d) (hj : Jet 1 4 25 f w) :
    ∃ R, (∀ i, 1 ≤ i → R.coeff i = W.coeff 0 * (w^7).coeff (19+i)) ∧
      Agree 6 (4*w^3*remainder w R) (7*Z) := by
  have hu : Agree 25 (w^4) f := by simpa only [pow_one] using hj.congr
  have he : Agree 25 (theta 7 4 (w^4) W) (-(7*(X^19*Z))) := by
    rw [← h.source,neg_neg]
    exact same_theta hu W
  have hh : theta 7 4 (w^4) (C (W.coeff 0)*w^7-W) = -theta 7 4 (w^4) W := by
    rw [theta_sub,theta_scale]
    suffices hz : theta 7 4 (w^4) (w^7) = 0 by rw [hz,mul_zero,zero_sub]
    rw [theta_eq,derivative_pow,derivative_pow]
    norm_num [map_ofNat]
    ring
  have hd : X^19 ∣ C (W.coeff 0)*w^7-W := by
    apply (theta_dvd_iff (m := 7) (by rw [eval_pow,hj.value,one_pow] : (w^4).eval 0 = 1)
      (by rw [eval_sub,eval_mul,eval_C,eval_pow,hj.value,one_pow,mul_one,
        coeff_zero_eq_eval_zero,sub_self]) (by decide : 0 < 4)).mp
    rw [hh]
    exact dvd_neg.mpr ((he.lower (by decide)).dvd
      (dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)))
  obtain ⟨R,hR⟩ := hd
  refine ⟨R,fun i hi => ?_,?_⟩
  · have ht := congrArg (fun p => coeff p (19+i)) hR
    rw [coeff_sub,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (h.dw.trans_lt (show 19 < 19+i by omega)),
      sub_zero,coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel_left] at ht
    exact ht.symm
  rw [hR,shift_tail] at hh
  rw [Agree,← neg_sub] at he
  have hz := dvd_neg.mp he
  rw [sub_eq_add_neg,← hh,show -(7*(X^19*Z)) + X^19*(4*w^3*remainder w R) =
    X^19*(4*w^3*remainder w R-7*Z) by ring,show 25 = 19+6 by decide,pow_add] at hz
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp hz

end J2.Fourteen
