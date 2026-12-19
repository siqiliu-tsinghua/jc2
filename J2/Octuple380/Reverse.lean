module

public import J2.Octuple380.Mirror

/-! # The low end of the quotient and the reversed system -/

@[expose] public section
noncomputable section
namespace J2.Octuple380
open Polynomial IntegralAxis

variable {K : Type*} [Field K] {a b c d u v w k t J : K}
    {A B D H I L V W M N Z U S E R P Q f g T : K[X]} {i j n m : ℕ}

local notation "δ" => GD.radial

theorem Normal.dv (h : Normal A D U B W L V a b J) : V.natDegree ≤ 39 := by
  by_cases hv : V = 0
  · simp [hv]
  have hd : (L+X^2*derivative A*U^2).natDegree ≤ 48 := by
    have ha := h.da
    have := natDegree_derivative_le A
    have hu := h.du
    have hl := h.dl
    compute_degree
    omega
  rw [← h.quotient,natDegree_mul (ne_zero_of_natDegree_gt (show 0 < A.natDegree by rw [h.da]; decide)) hv,h.da] at hd
  omega

theorem Normal.bottom (h : Normal A D U B W L V a b J) :
    V.coeff 0 = 0 ∧ V.coeff 1 = b^2 := by
  have he := h.quotient
  rw [mul_assoc (X^2)] at he
  have h₁ := congrArg (fun T : K[X] => T.coeff 1) he
  have h₂ := congrArg (fun T : K[X] => T.coeff 2) he
  have hh (i : ℕ) : (A*V).coeff i =
      ∑ j ∈ Finset.range (i+1), A.coeff j*V.coeff (i-j) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A.coeff i*V.coeff j)]
  have hz : V.coeff 0 = 0 := by
    norm_num [hh,Finset.sum_range_succ,h.a0,h.a1,X_pow_dvd_iff.mp h.cube 1 (by decide),
      X_pow_dvd_iff.mp (dvd_mul_right (X^2) (derivative A*U^2)) 1 (by decide)] at h₁
    exact h₁
  refine ⟨hz,?_⟩
  have hp (P : K[X]) : (X^2*P).coeff 2 = P.coeff 0 := by simpa using coeff_X_pow_mul P 2 0
  norm_num [hh,Finset.sum_range_succ,h.a0,hz,X_pow_dvd_iff.mp h.cube 2 (by decide),hp,
    coeff_derivative] at h₂
  simpa [pow_two,h.u0] using h₂.resolve_right h.a1

theorem Normal.quotient_rev (h : Normal A D U B W L V a b J) :
    let f := reflect 9 A
    f*reflect 39 V = X^37*reflect 11 L+(9*f-δ f)*(reflect 19 U)^2 := by
  have hu := h.du.le
  have hx := natDegree_mul_le.trans (add_le_add hu hu)
  have hr : (δ A* (U*U)).natDegree ≤ 9+(19+19) :=
    natDegree_mul_le.trans (add_le_add ((GD.radial_le _).trans h.da.le) hx)
  have he := congrArg (reflect 48) h.quotient
  rw [show X^2*derivative A*U^2 = X^1*(δ A*(U*U)) by unfold GD.radial; ring,
    reflect_add,shift_zero h.dl (by decide : 11+37=48),
    shift_reflect hr (by decide : 1+(9+(19+19))+0 = 48),pow_zero,one_mul,
    reflect_mul _ _ ((GD.radial_le _).trans h.da.le) hx,reflect_mul _ _ hu hu,
    GD.reflect_radial h.da.le] at he
  dsimp only
  rw [← reflect_mul _ _ h.da.le h.dv,pow_two]
  exact he

structure Reverse (f g U B W S V : K[X]) (a b J : K) : Prop where
  f0 : f.coeff 0 = 1
  g0 : g.coeff 0 = 1
  u0 : U.coeff 0 = 1
  df : f.natDegree ≤ 8
  dg : g.natDegree ≤ 13
  du : U.natDegree ≤ 19
  dv : V.natDegree ≤ 39
  u19 : U.coeff 19 = b
  v38 : V.coeff 38 = b^2
  v39 : V.coeff 39 = 0
  square : 3*W.coeff 0 = B.coeff 0^2
  jn : J ≠ 0
  angle : GD.theta 5 3 f g = C J*X^21
  first : GD.theta 7 3 f U = 6*C b*X^19*f-7*X^20*B
  second : 3*δ f*S-f*δ S-16*f*S = back f B W a b
  quotient : f*V = X^37*S+(9*f-δ f)*U^2

theorem Normal.reverse (h : Normal A D U B W L V a b J) :
    Reverse (reflect 9 A) (reflect 15 D) (reflect 19 U) (reflect 7 B)
      (reflect 5 W) (reflect 11 L) (reflect 39 V) a b J := by
  refine ⟨?_,?_,?_,?_,?_,natDegree_reflect_le.trans (max_le le_rfl h.du.le),
    natDegree_reflect_le.trans (max_le le_rfl h.dv),?_,?_,?_,?_,h.jn,h.angle_rev,
    h.first_rev,h.second_rev,h.quotient_rev⟩
  · simpa [coeff_reflect] using h.a9
  · simpa [coeff_reflect] using h.d15
  · simpa [coeff_reflect] using h.u19
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [coeff_reflect]
    rcases le_or_gt i 9 with ht|ht
    · rw [revAt_le ht,show 9-i = 0 by omega,h.a0]
    rw [revAt_eq_self_of_lt ht]
    exact coeff_eq_zero_of_natDegree_lt (by rw [h.da]; omega)
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    rw [coeff_reflect]
    rcases le_or_gt i 15 with ht|ht
    · rw [revAt_le ht]
      interval_cases i
      · exact h.d1
      exact h.d0
    rw [revAt_eq_self_of_lt ht]
    exact coeff_eq_zero_of_natDegree_lt (by rw [h.dd]; omega)
  · rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,h.u0]
  · rw [coeff_reflect,revAt_le (by decide)]
    exact h.bottom.2
  · rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,h.bottom.1]
  simpa [coeff_reflect] using h.square

end J2.Octuple380
