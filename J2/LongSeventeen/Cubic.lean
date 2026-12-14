module

public import J2.LongSeventeen.Normalize

/-! # The normalized cubic clock has no solution -/

@[expose] public section
noncomputable section
namespace J2.LongSeventeen
open Polynomial GD Seventeen

variable {K : Type*} [Field K] {P Q R : Plane K} {J : K} {H T D B G S : K[X]}
variable [CharZero K]

/-- A certificate in two indeterminates, after elimination of the three
nonconstant coefficients of the last clock factor. -/
theorem no_common {b c : K}
    (h4 : 90*b^2-221*b+56*c+514 = 0)
    (h5 : 282*b^2-282*b*c-239*b+311*c-556 = 0)
    (h6 : 14*b^2-148*b*c+139*b+44*c^2+86*c = 0) : False := by
  apply (by norm_num : (225381331416500:K) ≠ 0)
  linear_combination
    (19847194686*b*c+18344299292*b-19847194686*c^2-58049014121*c+350125081982)*h4
    + (-6334211070*b*c-2377790217*b-11674365468*c-81685322442)*h5
    + (-70032149649*b+25260065964*c+338876473796)*h6

set_option maxHeartbeats 3000000 in
theorem Cubic.impossible (h : Cubic D B G) : False := by
  have hD (i : ℕ) (hi : 3 < i) : D.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (h.hd.trans_lt hi)
  have hB (i : ℕ) (hi : 1 < i) : B.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (h.hb.trans_lt hi)
  have hG (i : ℕ) (hi : 3 < i) : G.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (h.hg.trans_lt hi)
  have he (i : ℕ) := congrArg (fun f : K[X] => f.coeff i) h.eqn
  have e1 := he 1
  have e2 := he 2
  have e3 := he 3
  have e4 := he 4
  have e5 := he 5
  have e6 := he 6
  norm_num [op,coeff_sub,coeff_ofNat_mul,convolution,Finset.sum_range_succ,radial_coeff,
    h.d₀,h.b₀,h.g₀,h.d₁,h.b₁,hD 4 (by decide),hD 5 (by decide),hD 6 (by decide),
    hB 2 (by decide),hB 3 (by decide),hB 4 (by decide),hB 5 (by decide),hB 6 (by decide),
    hG 4 (by decide),hG 5 (by decide),hG 6 (by decide)] at e1 e2 e3 e4 e5 e6
  let b := D.coeff 2
  let c := D.coeff 3
  have g1 : G.coeff 1 = 1 := by linear_combination e1/22
  rw [g1] at e2 e3 e4 e5
  have g2 : G.coeff 2 = 15/4-3/2*b := by unfold b; linear_combination e2/16
  unfold b at g2
  rw [g2] at e3 e4 e5 e6
  have g3 : G.coeff 3 = 7/10*b-11/5*c+139/20 := by
    unfold b c
    linear_combination e3/10
  unfold b c at g3
  rw [g3] at e4 e5 e6
  apply no_common (b := b) (c := c) <;> unfold b c
  · linear_combination -5*e4
  · linear_combination 10*e5
  linear_combination -5*e6

end J2.LongSeventeen
