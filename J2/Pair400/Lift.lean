module

public import J2.Pair400.Ray
public import J2.Good.ProjectivePair

/-! # 把首行之差按前三十一项同时归一化 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial TwoTwenty
open scoped Classical

variable {K : Type*} [Field K] {a b c d e u v w t z J : K}
    {f g k l F G H I U V W Z : K[X]} {i j r s m n N : ℕ}

open GD
variable {E : Type*} [Field E] {A : ValuationSubring K} {P Q R S : Polynomial A}
    {φ : A →+* E}

def Gap (n : ℕ) (f : K[X]) : Prop := ∀ i, n < i → i < 31 → f.coeff i = 0

structure Head (k : K[X]) : Prop where
  unit : k.coeff 0 = 1
  three : Gap 13 (k^3)
  four : Gap 18 (k^4)

theorem Gap.of_agree (ha : Agree 31 f g) (hg : Gap n g) : Gap n f :=
  fun _ hi hj => (ha.coeff hj).trans (hg _ hi hj)

theorem Gap.degree (ha : Agree 31 f g) (hg : g.natDegree ≤ n) : Gap n f :=
  Gap.of_agree ha (fun _ hi _ => coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi))

theorem Gap.sub (hf : Gap n f) (hg : Gap n g) (d : K) : Gap n (C d*(f-g)) := by
  intro i hi hj
  rw [coeff_C_mul,coeff_sub,hf i hi hj,hg i hi hj,sub_zero,mul_zero]

theorem Gap.reduce (h : Gap n (P.map A.subtype)) (φ : A →+* E) : Gap n (P.map φ) := by
  intro i hi hj
  have he := h i hi hj
  rw [coeff_map,map_eq_zero_iff A.subtype A.subtype_injective] at he
  rw [coeff_map,he,map_zero]

theorem Gap.cancel {d : K} (hd : d ≠ 0) (h : Gap n (C d*f)) : Gap n f := by
  intro i hi hj
  have he := h i hi hj
  rw [coeff_C_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hd

theorem cut31 (f : K[X]) : ∃ p : K[X], Agree 31 f p ∧ p.natDegree < 31 := by
  have hx : (X:K[X])^31 ≠ 1 := by
    intro h
    have he := congrArg natDegree h
    rw [natDegree_X_pow,natDegree_one] at he
    contradiction
  refine ⟨f %ₘ X^31,⟨f /ₘ X^31,sub_eq_iff_eq_add'.mpr (modByMonic_add_div ..).symm⟩,?_⟩
  simpa using natDegree_modByMonic_lt f (monic_X_pow 31) hx

theorem Gap.rep (h : Gap n f) : ∃ p : K[X], p.natDegree ≤ n ∧ Agree 31 f p := by
  obtain ⟨p,hp,dp⟩ := cut31 f
  refine ⟨p,natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,hp⟩
  by_cases hj : i < 31
  · rw [← hp.coeff hj,h i hi hj]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem norm_diff [IsAlgClosed K] (φ : A →+* E) (he : ¬ Agree 31 f g) :
    ∃ (d : K) (R : Polynomial A), Agree 31 (R.map A.subtype) (C d*(f-g)) ∧
      ¬ Agree 31 (R.map φ) 0 := by
  obtain ⟨t,ht,dt⟩ := cut31 (f-g)
  have h : ∃ i : Fin 31, t.coeff i ≠ 0 := by
    by_contra! hn
    exact he (Agree.of_coeff fun i hi => sub_eq_zero.mp
      (by rw [← coeff_sub,ht.coeff hi]; exact hn ⟨i,hi⟩))
  obtain ⟨d,_,hm,j,hj⟩ := Good.weighted A (fun i : Fin 31 => t.coeff i)
    (fun _ => 1) (fun _ => Nat.one_pos) h
  simp only [pow_one] at hm hj
  obtain ⟨R,hR⟩ := Good.lift_multiple (p := t) (d := d) (A := A)
    (fun i hi => hm ⟨i,by omega⟩)
  refine ⟨d,R,by rw [hR]; exact (Agree.refl _).mul ht.symm,?_⟩
  intro h
  have h₁ : R.coeff j = 1 := by
    apply A.subtype_injective
    rw [← coeff_map,hR,coeff_C_mul,mul_comm,hj,map_one]
  have hh := h.coeff j.isLt
  rw [coeff_map,h₁,map_one,coeff_zero] at hh
  exact one_ne_zero hh

theorem diff_tilt (he : Agree 10 (tilt 1 u f) (tilt 1 v g))
    (hr : Agree 31 k (C d*(f-g))) :
    Agree 10 (tilt 1 u k) (tilt 0 (d*(v-u)) g) := by
  apply (beam_agree (hr.lower (by decide)) _ _ _ _).trans
  rw [Agree]
  convert (dvd_mul_of_dvd_right (show X^10 ∣ tilt 1 u f-tilt 1 v g from he) (C d)) using 1
  simp only [tilt,beam,GD.radial,derivative_mul,derivative_C,map_sub,map_mul,map_one,map_zero]
  ring

theorem diff_origin (hf : Head f) (hg : Head g)
    (hr : Agree 31 (R.map A.subtype) (C d*(f-g))) (φ : A →+* E) :
    (R.map φ).coeff 0 = 0 := by
  have hh := hr.coeff (by decide : 0 < 31)
  rw [coeff_map,coeff_C_mul,coeff_sub,hf.unit,hg.unit,sub_self,mul_zero,
    map_eq_zero_iff A.subtype A.subtype_injective] at hh
  rw [coeff_map,hh,map_zero]

theorem divided {c : E} {k : E[X]}
    (hP : Gap n ((P.map A.subtype)^i)) (hQ : Gap n ((Q.map A.subtype)^i))
    (hr : Agree 31 (R.map A.subtype) (C d*(P.map A.subtype-Q.map A.subtype)))
    (hs : (P-Q)*S = P^i-Q^i) (hc : c ≠ 0) (he : Agree 31 (S.map φ) (C c*k)) :
    Gap n (k*R.map φ) := by
  have hh : Gap n ((S*R).map A.subtype) := by
    rw [Polynomial.map_mul]
    apply Gap.of_agree ((Agree.refl _).mul hr)
    have hx := congrArg (Polynomial.map A.subtype) hs
    simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow] at hx
    rw [mul_left_comm, mul_comm (S.map A.subtype),hx]
    exact hP.sub hQ d
  have hv := hh.reduce φ
  rw [Polynomial.map_mul] at hv
  apply Gap.cancel hc
  rw [← mul_assoc]
  exact Gap.of_agree (he.symm.mul (.refl _)) hv

theorem diff_three [CharP E 31] (hP : Head (P.map A.subtype)) (hQ : Head (Q.map A.subtype))
    (hr : Agree 31 (R.map A.subtype) (C d*(P.map A.subtype-Q.map A.subtype)))
    (he : Agree 31 (P.map φ) (Q.map φ)) :
    Gap 13 ((P.map φ)^2*R.map φ) := by
  have hn : (3:E) ≠ 0 := by exact_mod_cast small_ne (K := E) 3 (by decide) (by decide)
  apply divided (S := P^2+P*Q+Q^2) hP.three hQ.three hr (by ring) hn
  rw [Polynomial.map_add,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_mul,
    Polynomial.map_pow,map_ofNat]
  apply (((Agree.refl _).add ((Agree.refl _).mul he.symm)).add (he.symm.pow 2)).trans
  rw [show (P.map φ)^2+P.map φ*P.map φ+(P.map φ)^2 = 3*(P.map φ)^2 by ring]
  exact Agree.refl _

theorem diff_four [CharP E 31] (hP : Head (P.map A.subtype)) (hQ : Head (Q.map A.subtype))
    (hr : Agree 31 (R.map A.subtype) (C d*(P.map A.subtype-Q.map A.subtype)))
    (he : Agree 31 (P.map φ) (Q.map φ)) :
    Gap 18 ((P.map φ)^3*R.map φ) := by
  have hn : (4:E) ≠ 0 := by exact_mod_cast small_ne (K := E) 4 (by decide) (by decide)
  apply divided (S := (P+Q)*(P^2+Q^2)) hP.four hQ.four hr (by ring) hn
  rw [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_pow,map_ofNat]
  apply (((Agree.refl _).add he.symm).mul ((Agree.refl _).add (he.symm.pow 2))).trans
  rw [show (P.map φ+P.map φ)*((P.map φ)^2+(P.map φ)^2) = 4*(P.map φ)^3 by ring]
  exact Agree.refl _

theorem lift_equal [IsAlgClosed K] [CharZero K] [CharP E 31] {a b : E}
    (hP : Head (P.map A.subtype)) (hQ : Head (Q.map A.subtype))
    (h : Agree 10 (tilt 1 u (P.map A.subtype)) (tilt 1 v (Q.map A.subtype)))
    (he : Agree 31 (P.map φ) (Q.map φ)) (hm : Mark E m n a b)
    (hk : Agree 31 (P.map φ) (bin m n a b)) :
    Agree 31 (P.map A.subtype) (Q.map A.subtype) := by
  by_contra hn
  obtain ⟨d,R,hr,hd⟩ := norm_diff φ hn
  have hq : Q.coeff 0 = 1 := by
    apply A.subtype_injective
    rw [← coeff_map,hQ.unit,map_one]
  obtain ⟨w,x,y,hw,hx⟩ := tilt_reduce (P := R) (u := u) (v := d*(v-u)) φ 0 hq (by rw [map_zero]; exact diff_tilt h hr)
  rw [map_zero,mul_zero] at hx
  obtain ⟨p,dp,hp⟩ := (diff_three hP hQ hr he).rep
  obtain ⟨q,dq,hq'⟩ := (diff_four hP hQ hr he).rep
  have hpn : p ≠ 0 := by
    intro hz
    rw [hz,Agree,sub_zero,xpow_cancel (by
      rw [eval_pow,← coeff_zero_eq_eval_zero,hk.coeff (by decide),bin_unit,one_pow]
      exact one_ne_zero)] at hp
    apply hd
    rwa [Agree,sub_zero]
  have hh : Tangent (P.map φ) (R.map φ) :=
    ⟨⟨diff_origin hP hQ hr φ,w,x,y,hw,
      hx.trans (beam_agree (he.symm.lower (by decide)) ..)⟩,p,q,hpn,dp,dq,hp,hq'⟩
  exact hh.impossible hm hk

end J2.Pair400
