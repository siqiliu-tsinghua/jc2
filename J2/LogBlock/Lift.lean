module

public import J2.Good.Closed

/-! # Monic factors and coprime pairs over a valuation ring with algebraically closed fraction field -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O

variable [IsAlgClosed K] {P Q : O[X]}

theorem linear_factor (hp : P.Monic) (hd : 0 < P.natDegree) :
    ∃ (x : O) (U : O[X]), P = (X-C x)*U ∧ U.Monic ∧ P.natDegree = U.natDegree+1 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (P.map O.subtype) (by
    rw [degree_map_eq_of_injective O.subtype_injective,degree_eq_natDegree hp.ne_zero]
    exact_mod_cast hd.ne')
  have hi : IsIntegral O x := by
    refine ⟨P,hp,?_⟩
    rwa [IsRoot,eval_map] at hx
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hy : P.IsRoot y := by
    apply O.subtype_injective
    rw [map_zero,← eval_map_apply]
    exact hx
  obtain ⟨U,hU⟩ := dvd_iff_isRoot.mpr hy
  rw [hU] at hp
  have hm := (monic_X_sub_C y).of_mul_monic_left hp
  exact ⟨_,_,hU,hm,by rw [hU,(monic_X_sub_C _).natDegree_mul hm,natDegree_X_sub_C,add_comm]⟩

theorem lift_coprime (hp : P.Monic) (hc : IsCoprime (P.map red) (Q.map red)) :
    IsCoprime P Q := by
  induction hd : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hn : n = 0
    · rw [eq_one_of_monic_natDegree_zero hp (hd.trans hn)]
      exact isCoprime_one_left
    obtain ⟨x,U,hU,hm,he⟩ := linear_factor hp (by omega)
    rw [hU,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X] at hc
    rw [hU]
    refine IsCoprime.mul_left ?_ (ih _ (by omega) hm hc.of_mul_left_right rfl)
    have hh := hc.of_mul_left_left.map (evalRingHom (red x))
    simp only [coe_evalRingHom,eval_sub,eval_X,eval_C,sub_self,eval_map_apply,
      isCoprime_zero_left] at hh
    have hu := (residue_ne_zero_iff_isUnit _).mp hh.ne_zero
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨V,hV⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := x)
    refine ⟨-(C b*V),C b,?_⟩
    rw [show -(C b*V)*(X-C x)+C b*Q = C b*(Q-(X-C x)*V) by ring,
      ← hV,sub_sub_cancel,← map_mul,mul_comm,hb,map_one]

theorem lift_pair (hp : P.Monic) {A B : E[X]} (ha : A.Monic) (hb : B.Monic)
    (he : P.map red = A*B) :
    ∃ U V : O[X], P = U*V ∧ U.Monic ∧ V.Monic ∧ U.map red = A ∧ V.map red = B := by
  induction hd : P.natDegree using Nat.strong_induction_on generalizing P A B with
  | h n ih =>
    by_cases hn : n = 0
    · have hh := hp.natDegree_map red
      rw [he,ha.natDegree_mul hb] at hh
      rw [eq_one_of_monic_natDegree_zero hp (by omega),eq_one_of_monic_natDegree_zero ha (by omega),
        eq_one_of_monic_natDegree_zero hb (by omega)]
      exact ⟨1,1,by simp,monic_one,monic_one,by simp,by simp⟩
    obtain ⟨x,U,hU,hm,hu⟩ := linear_factor hp (by omega)
    rw [hU,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X] at he
    have hh := congrArg (eval (red x)) he
    rw [eval_mul,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,eq_comm,mul_eq_zero] at hh
    have hnz := X_sub_C_ne_zero (red x)
    rcases hh with hx|hx
    · obtain ⟨A',ha'⟩ := dvd_iff_isRoot.mpr (show A.IsRoot (red x) from hx)
      rw [ha'] at ha he
      rw [mul_assoc] at he
      obtain ⟨p,q,hp',hp₁,hq₁,hp₂,hq₂⟩ := ih U.natDegree (by omega) hm
        ((monic_X_sub_C _).of_mul_monic_left ha) hb (mul_left_cancel₀ hnz he) rfl
      exact ⟨(X-C x)*p,q,by rw [hU,hp',mul_assoc],(monic_X_sub_C _).mul hp₁,hq₁,
        by rw [Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,hp₂,ha'],hq₂⟩
    obtain ⟨B',hb'⟩ := dvd_iff_isRoot.mpr (show B.IsRoot (red x) from hx)
    rw [hb'] at hb he
    rw [mul_left_comm A] at he
    obtain ⟨p,q,hp',hp₁,hq₁,hp₂,hq₂⟩ := ih U.natDegree (by omega) hm ha
      ((monic_X_sub_C _).of_mul_monic_left hb) (mul_left_cancel₀ hnz he) rfl
    exact ⟨p,(X-C x)*q,by rw [hU,hp',mul_left_comm],hp₁,(monic_X_sub_C _).mul hq₁,
      hp₂,by rw [Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,hq₂,hb']⟩

end J2.LogBlock
