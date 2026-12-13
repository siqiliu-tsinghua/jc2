module

public import J2.TwoHundred.Seven.Obstruction
public import J2.GD.Jet.Truncate

/-! # Remove the homogeneous solution in the second angular equation -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.TwoHundred.Seven

variable {K : Type*} [Field K] [CharZero K] {f g p q t u N H S : Polynomial K}
  {d c b κ r l : K}

theorem residual (hn : N.natDegree ≤ 11)
    (he : GD.theta 5 3 f N = X^11*(5*X*S-54*f))
    (hj : GD.Jet 5 3 12 f H) (hh : H.natDegree < 12) :
    C (11*N.coeff 0) * GD.theta 5 3 f H = X^12*(55*S-90*derivative f) := by
  let W := C (11:K)*N-C (18:K)*X^11
  have hw : GD.theta 5 3 f W = X^12*(55*S-90*derivative f) := by
    rw [show W = _ from rfl,GD.theta_sub,GD.theta_scale,GD.theta_scale,
      he,GD.theta_X_pow,GD.radial]
    norm_num [map_ofNat]
    ring
  have hu : (W-C (11*N.coeff 0)*H).eval 0 = 0 := by
    rw [eval_sub,eval_mul,eval_C,hj.value]
    simp [W,← coeff_zero_eq_eval_zero]
  have hd : X^12 ∣ W-C (11*N.coeff 0)*H := by
    apply (GD.theta_dvd_iff (m := 5) hj.base hu hj.den).mp
    rw [GD.theta_sub,hw,GD.theta_scale]
    exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_right hj.theta_eq _)
  have hW : W.natDegree ≤ 11 :=
    (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans hn)
      ((natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow])))
  have hd' : (W-C (11*N.coeff 0)*H).natDegree < (X^12:Polynomial K).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_sub_le ..).trans_lt
      (max_lt (by omega) ((natDegree_C_mul_le ..).trans_lt hh))
  rw [sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hd hd'),GD.theta_scale] at hw
  exact hw

theorem Model.rows (h : Model f g p q t u d c b κ) (hs : First f g p q r l)
    (hf : f.coeff 0 = 1) :
    ∃ (H : Polynomial K) (a : K), GD.Jet 5 3 12 f H ∧ H.natDegree < 12 ∧
      ∀ i : ℕ, a*(GD.theta 5 3 f H).coeff (i+12) =
        55*(corrected r f t).coeff i - 90*(i+1:K)*f.coeff (i+1) := by
  obtain ⟨H,hj,hh⟩ := GD.jet_truncate 5 (by decide : 0 < 3) (by decide : 0 < 12)
    (show f.eval 0 = 1 by rw [← coeff_zero_eq_eval_zero,hf])
  obtain ⟨N,hn,he⟩ := h.obstruction hs
  refine ⟨H,11*N.coeff 0,hj,hh,fun i => ?_⟩
  rw [← coeff_C_mul,residual hn he hj hh,coeff_X_pow_mul,coeff_sub,coeff_ofNat_mul,
    coeff_ofNat_mul,coeff_derivative]
  ring

end J2.TwoHundred.Seven
