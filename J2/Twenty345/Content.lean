module

public import J2.Twenty345.Transport

/-! # The loss of numerator degree under a change of scale -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

variable {ι K : Type*} [Field K] {s t : Finset ι} {m : ι → ℕ}
    {A : ValuationSubring K} {x y : ι → A} {u v a d : A} {z : ResidueField A} {i : ι}
variable {B E : Polynomial A} {r : A} {k : ℕ}

theorem map_blow (B : Polynomial A) (a : A) (hd : residue A d = 0) :
    (blow B a d).map (residue A) = C ((B.map (residue A)).eval (residue A a)) := by
  simp [blow,Polynomial.map_comp,Polynomial.map_mul,hd,comp_C]

namespace Lifted

variable (l : Lifted B E a d r)
include l

theorem at_unit (hs : residue A d = 0) (hu : (B.map (residue A)).eval (residue A a) ≠ 0) :
    IsUnit r ∧ (E.map (residue A)).natDegree = 0 := by
  have he := map_blow B a hs
  rw [l.eqn,Polynomial.map_mul,map_C] at he
  have hr : residue A r ≠ 0 := fun h => (C_ne_zero.mpr hu) (by rw [← he,h,map_zero,zero_mul])
  exact ⟨(residue_ne_zero_iff_isUnit _).mp hr,by
    rw [← natDegree_C_mul hr,he,natDegree_C]⟩

theorem coeff (j : ℕ) :
    (B.comp (X+C a)).coeff j * d^j = r * E.coeff j := by
  have he := congrArg (fun f : Polynomial A => f.coeff j) l.eqn
  rw [← comp_C_mul_X_coeff,comp_assoc,add_comp,X_comp,C_comp,add_comm (C d*X)]
  exact he.trans (coeff_C_mul ..)

theorem full (hd : d ≠ 0) (hs : residue A d = 0)
    (hb : B.map (residue A) ≠ 0) (he : E.map (residue A) ≠ 0)
    (hB : B.natDegree ≤ k) (hk : (E.map (residue A)).natDegree = k) :
    Associated r (d^k) ∧ ∀ z : ResidueField A, z ≠ residue A a →
      (B.map (residue A)).eval z ≠ 0 := by
  let W := B.comp (X+C a)
  have hW : W.natDegree ≤ k := by
    rw [show W = B.comp (X+C a) from rfl,natDegree_comp,natDegree_X_add_C,mul_one]
    exact hB
  have he' : IsUnit (E.coeff k) := by
    rw [← residue_ne_zero_iff_isUnit,← coeff_map,← hk,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr he
  have hdv : d^k ∣ r := by
    have hh := (associated_mul_unit_right r _ he').symm.dvd
    rw [← l.coeff k] at hh
    exact (dvd_mul_left ..).trans hh
  have h₀ (j : ℕ) (hj : j < k) : residue A (W.coeff j) = 0 := by
    have hh : d^(k-j) ∣ W.coeff j := by
      obtain ⟨v,hv⟩ := hdv
      refine ⟨v*E.coeff j,mul_right_cancel₀ (pow_ne_zero j hd) ?_⟩
      rw [show W.coeff j*d^j = _ from l.coeff j,hv]
      calc
        _ = (d^(k-j) * d^j*v)*E.coeff j := by rw [← pow_add,Nat.sub_add_cancel hj.le]
        _ = _ := by ring
    obtain ⟨v,hv⟩ := hh
    rw [hv,map_mul,map_pow,hs,zero_pow (by omega : k-j ≠ 0),zero_mul]
  let b := residue A (W.coeff k)
  have hw : W.map (residue A) = C b*X^k := by
    ext j
    rw [coeff_map,coeff_C_mul_X_pow]
    split
    next he => rw [he]
    next he =>
      rcases lt_or_gt_of_ne he with h|h
      · exact h₀ j h
      · rw [coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  have hh : B.map (residue A) = C b*(X-C (residue A a))^k := by
    have hz := congrArg (fun f : Polynomial (ResidueField A) => f.comp (X-C (residue A a))) hw
    simpa only [W,Polynomial.map_comp,Polynomial.map_add,map_X,map_C,comp_assoc,add_comp,X_comp,
      C_comp,sub_add_cancel,comp_X,mul_comp,pow_comp] using hz
  have hn : b ≠ 0 := fun he => hb (by rw [hh,he,map_zero,zero_mul])
  refine ⟨associated_of_dvd_dvd ?_ hdv,fun z hz => ?_⟩
  · have hu := (associated_unit_mul_left (d^k) _ ((residue_ne_zero_iff_isUnit _).mp hn)).dvd
    rw [show W.coeff k*d^k = _ from l.coeff k] at hu
    exact (dvd_mul_right ..).trans hu
  rw [hh,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C]
  exact mul_ne_zero hn (pow_ne_zero _ (sub_ne_zero.mpr hz))

end Lifted

end J2.Twenty345
