module

public import J2.TwentyFour396.CubeProduct

/-! # Transport the two free variations to the cube root, through degree five -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial GD

variable {K : Type*} [Field K] {p r : ℕ → K[X]} {y f g : K[X]}
  {a c h : K} {s : Units3 K}

/-- The cube in the first four rows. Only powers zero through five are needed. -/
structure Cubic (p r : ℕ → K[X]) : Prop where
  unit : (r 0).coeff 0 = 1
  base : Agree 6 (p 0) (r 0^3)
  first : Agree 6 (p 1) (3*r 0^2*r 1)
  second : Agree 6 (p 2) (3*r 0^2*r 2+3*r 0*r 1^2)
  third : Agree 6 (p 3) (3*r 0^2*r 3+6*r 0*r 1*r 2+r 1^3)

def correction (y : K[X]) (a : K) := C (a/3)*X*(7*y-3*GD.radial y)

def motion (y : K[X]) (c h : K) :=
  X*((25*C c-2*C h)*y-11*C c*GD.radial y)

structure Lift (r : ℕ → K[X]) (s : Units3 K) (h a c : K) : Prop where
  first : Agree 6 (r 1) (weight (s.e1 1) (r 0))
  second : Agree 6 (r 2) (weight (s.e2 1) (r 0)+correction (r 0) a)
  third : Agree 6 (11*(r 3-weight (s.e3 1) (r 0)-weight (s.mix 1) (correction (r 0) a)))
    (motion (r 0) c h)

namespace Cubic
variable [CharZero K]

private theorem cancel (hu : y.coeff 0 = 1) (he : Agree 6 (3*y^2*f) (3*y^2*g)) :
    Agree 6 f g := by
  have hn : (3*y^2).eval 0 ≠ 0 := by
    rw [eval_mul,eval_pow,← coeff_zero_eq_eval_zero y,hu,one_pow,mul_one]
    norm_num
  unfold Agree at he
  rw [← mul_sub] at he
  exact (xpow_cancel hn).mp he

omit [CharZero K] in
theorem jet (u : Cubic p r) (hp : (p 0).coeff 0 = 1) :
    Jet 1 3 6 (p 0) (r 0) := by
  refine ⟨by decide,by rw [← coeff_zero_eq_eval_zero,hp],
    by rw [← coeff_zero_eq_eval_zero,u.unit],?_⟩
  rw [pow_one]
  exact u.base.symm

private theorem second_step (d : Response p s h a c) (u : Cubic p r) :
    Agree 6 (p 2 - weight (s.e2 3) (p 0)) (3*r 0^2*correction (r 0) a) := by
  rw [d.second]
  apply ((Agree.refl (C a*X)).mul (((Agree.refl 7).mul u.base).sub u.base.radial)).trans
  have he : 3*C (a/3) = C a := by
    rw [← map_ofNat (C : K →+* K[X]) 3,← map_mul,mul_div_cancel₀ _ (by norm_num)]
  rw [correction,show C a = 3*C (a/3) from he.symm]
  norm_num [GD.radial,derivative_pow,map_ofNat]
  convert Agree.refl _ using 1
  ring

omit [CharZero K] in
private theorem third_step (d : Response p s h a c) (u : Cubic p r) :
    Agree 6 (11*(p 3-weight (s.e3 3) (p 0)-
      weight (s.mix 3) (p 2-weight (s.e2 3) (p 0)))) (3*r 0^2*motion (r 0) c h) := by
  rw [d.third]
  apply ((Agree.refl X).mul (((Agree.refl _).mul u.base).sub
    ((Agree.refl _).mul u.base.radial))).trans
  rw [motion]
  norm_num [GD.radial,derivative_pow,map_ofNat]
  convert Agree.refl _ using 1
  ring

theorem lift (u : Cubic p r) (d : Response p s h a c) : Lift r s h a c := by
  have h₁ : Agree 6 (r 1) (weight (s.e1 1) (r 0)) := by
    apply cancel u.unit
    have hw := weight_agree (s.e1 3) u.base
    rw [← d.first,s.first_cube] at hw
    exact u.first.symm.trans hw
  have h₂ : Agree 6 (r 2) (weight (s.e2 1) (r 0)+correction (r 0) a) := by
    apply cancel u.unit
    have hw := (weight_agree (s.e2 3) u.base).add (second_step d u)
    rw [s.second_cube,add_sub_cancel] at hw
    have hc := ((Agree.refl (3*r 0)).mul (h₁.pow 2))
    have hv := (u.second.symm.trans hw).sub hc
    rw [add_sub_cancel_right] at hv
    apply hv.trans
    convert Agree.refl _ using 1
    ring
  refine ⟨h₁,h₂,cancel u.unit ?_⟩
  have hb := weight_agree (s.e3 3) u.base
  have hm := weight_agree (s.mix 3) (second_step d u)
  have ht := third_step d u
  have hc := (((Agree.refl (6*r 0)).mul h₁).mul h₂).add (h₁.pow 3)
  have hl := u.third.trans (show Agree 6 _ _ from by
    rw [add_assoc]
    exact (Agree.refl _).add hc)
  have hv := (Agree.refl 11).mul ((hl.sub hb).sub hm)
  rw [s.third_cube,s.mix_cube] at hv
  convert hv.symm.trans ht using 1
  ring

end Cubic
end J2.TwentyFour396
