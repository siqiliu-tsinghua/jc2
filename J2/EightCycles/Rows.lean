module

public import J2.EightCycles.Solve

/-! # Four scalar equations from the vanishing jet coefficients -/

@[expose] public section
noncomputable section
namespace J2.EightCycles
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {f g l : Polynomial K} {x y z u : K}

structure Rows (x y z : K) : Prop where
  e6 : 20922701769018*x^6-179019406727073*x^4*y+267553933818075*x^3*z+434615378328351*x^2*y^2-1078812130432275*x*y*z-209960309580804*y^3+1141462449232750*z^2 = 0
  e7 : 85499206701048*x^7-697648053677058*x^5*y+1111356049098060*x^4*z+1504745954451531*x^3*y^2-4045059037806615*x^2*y*z-304662962345589*x*y^3+5641565627466250*x*z^2-2016319889738385*y^2*z = 0
  e8 : 34432691102921034*x^8-44888307455820402*x^6*y+496933626274292025*x^5*z-1367306286196537629*x^4*y^2+1158949016867103525*x^3*y*z+4411450480722863877*x^2*y^3+4885375552809460250*x^2*z^2-13546701714360152025*x*y^2*z-1534862353113072441*y^4+7786010451822823875*y*z^2 = 0
  e9 : -71557591968348192*x^9+6150634546451342220*x^7*y+15839679853402327692*x^6*z-38690050162428973062*x^5*y^2-60142329076782879702*x^4*y*z+34600606937657224452*x^3*y^3+269144701310010692350*x^3*z^2+117419447363031924804*x^2*y^2*z+112268330094211479531*x*y^4-371166689574486053325*x*y*z^2-690648014563421200461*y^3*z+797817581616568506000*z^3 = 0

set_option maxHeartbeats 2800000 in
theorem Solved.rows (h : Solved f g x y z) (jet : Jet 2 3 13 f g)
    (df : f.natDegree = 8) (dg : g.natDegree = 5) : Rows x y z := by
  have hf (j : ℕ) (hj : 8 < j) : f.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hg (j : ℕ) (hj : 5 < j) : g.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h₀ : g.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero,jet.value]
  constructor
  · have e := jet.recurrence 6 (by decide)
    norm_num [Finset.sum_range_succ,h₀,hf,hg,h.f1,h.f2,h.f3,h.f4,h.f5,
      h.f6,h.f7,h.f8,h.g1,h.g2,h.g3,h.g4,h.g5] at e
    linear_combination -116887626051350375*e/192
  · have e := jet.recurrence 7 (by decide)
    norm_num [Finset.sum_range_succ,h₀,hf,hg,h.f1,h.f2,h.f3,h.f4,h.f5,
      h.f6,h.f7,h.f8,h.g1,h.g2,h.g3,h.g4,h.g5] at e
    linear_combination -444172978995131425*e/224
  · have e := jet.recurrence 8 (by decide)
    norm_num [Finset.sum_range_succ,h₀,hf,hg,h.f1,h.f2,h.f3,h.f4,h.f5,
      h.f6,h.f7,h.f8,h.g1,h.g2,h.g3,h.g4,h.g5] at e
    linear_combination -7806340105839434794375*e/1792
  · have e := jet.recurrence 9 (by decide)
    norm_num [Finset.sum_range_succ,h₀,hf,hg,h.f1,h.f2,h.f3,h.f4,h.f5,
      h.f6,h.f7,h.f8,h.g1,h.g2,h.g3,h.g4,h.g5] at e
    linear_combination -29664092402189852218625*e/64

end J2.EightCycles
