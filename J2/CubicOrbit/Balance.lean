module

public import J2.GD.Jet.Companion
public import J2.OuterFour.Mother
public import J2.Good.Family

/-! # The normalized cubic representative and its two simultaneous equations -/

@[expose] public section
noncomputable section
namespace J2.CubicOrbit
open Polynomial GD OuterFour

variable {K : Type*} [Field K] {A H G L F : K[X]} {a b c d z : K} {i j n : ℕ}

structure Balance (A H G L : K[X]) : Prop where
  a0 : A.coeff 0 = 1
  h0 : H.coeff 0 = 1
  g0 : G.coeff 0 = 1
  l0 : L.coeff 0 = 1
  da : A.natDegree ≤ 1
  dh : H.natDegree ≤ 3
  dg : G.natDegree ≤ 13
  dl : L.natDegree ≤ 10
  first : X^17 ∣ theta 3 2 (A^6*H) G
  second : 17*(A^6*H*L)-theta 3 1 (A^6*H) L = 17*(A^5*G)

theorem one_sub_degree : (1-X : K[X]).natDegree = 1 := by
  rw [← neg_sub,natDegree_neg,← map_one C,natDegree_X_sub_C]

theorem source [CharZero K] (h : Jet 3 2 17 ((1-X)^6*H) G)
    (dh : H.natDegree = 3) (dg : G.natDegree ≤ 13) :
    ∃ c : K, c ≠ 0 ∧ theta 3 2 ((1-X)^6*H) G = C c*(X^17*(1-X)^5) := by
  have hd : ((1-X)^6*H).natDegree = 9 := by
    rw [natDegree_mul (pow_ne_zero _ (ne_zero_of_natDegree_gt
      (one_sub_degree.trans_gt (by decide : 0 < 1)))) (ne_zero_of_natDegree_gt
      (dh.trans_gt (by decide : 0 < 3))),natDegree_pow,one_sub_degree,dh]
  obtain ⟨hn,he⟩ := theta_degree (m := 3) (n := 2)
    (ne_zero_of_natDegree_gt (hd.trans_gt (by decide : 0 < 9)))
    (show G ≠ 0 by intro hz; have := h.value; simp [hz] at this) (by omega)
  have hv : (1-X)^5 ∣ theta 3 2 ((1-X)^6*H) G := by
    refine ⟨X*(3*G*(6*derivative (1-X)*H+(1-X)*derivative H)-2*((1-X)*H)*derivative G),?_⟩
    rw [theta_eq,derivative_mul,derivative_pow]
    norm_num [map_ofNat]; ring
  obtain ⟨E,hE⟩ := hv
  have hx := h.theta_eq
  rw [hE,xpow_cancel (by simp)] at hx
  have hne := right_ne_zero_of_mul (hE.symm.trans_ne hn)
  rw [hE,natDegree_mul (left_ne_zero_of_mul (hE.symm.trans_ne hn)) hne,natDegree_pow,
    one_sub_degree,hd] at he
  have ht : 17 ≤ E.natDegree := by
    simpa using natDegree_le_of_dvd hx hne
  have hh : E.natDegree = 17 := by omega
  have hm := polynomial_single (f := E) (n := 17) (by
    intro i hi
    rcases lt_or_gt_of_ne hi with hi|hi
    · exact X_pow_dvd_iff.mp hx i hi
    exact coeff_eq_zero_of_natDegree_lt (hh.trans_lt hi))
  refine ⟨E.coeff 17,?_,?_⟩
  · rw [← hh,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hne
  rw [hE]
  conv_lhs => rw [hm]
  ring

theorem balance [CharZero K] (p : Mother H 3) :
    ∃ G L, Balance (1-X) H.reverse G L := by
  have hd : H.reverse.natDegree = 3 := by
    apply le_antisymm ((reverse_natDegree_le _).trans_eq p.degree)
    apply le_natDegree_of_ne_zero
    rw [coeff_reverse,p.degree,revAt_le le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
    exact p.zero
  obtain ⟨G,hg,dg⟩ := p.jet
  obtain ⟨c,hc,he⟩ := source hg hd dg
  obtain ⟨L,hl,hu,hv⟩ := companion hg (by decide) hc
    (by rw [coeff_zero_eq_eval_zero]; simp) he
  refine ⟨G,L,by simp,by rw [coeff_zero_eq_eval_zero,reverse_origin p.monic],
    by rw [coeff_zero_eq_eval_zero,hg.value],hl,one_sub_degree.le,hd.le,dg,?_,hg.theta_eq,?_⟩
  · have hp := natDegree_mul_le (p := (1-X:K[X])^6) (q := H.reverse)
    rw [natDegree_pow,one_sub_degree,hd] at hp
    omega
  simpa using hu

end J2.CubicOrbit
