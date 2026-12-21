module

public import J2.ThreeNinetyOne.Eleven.SingleModel

/-! # The missing coefficient when the first six entries are linear -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent

variable [CharP K 7]

theorem first_term (t : K[X]) : term₀ t =
    -8*t.coeff 0^7*(t.coeff 0*t.coeff 5+t.coeff 1*t.coeff 4+t.coeff 2*t.coeff 3) := by
  have he : Agree 6 (t^7) (C (t.coeff 0^7)) := by
    have hx := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (show (t-C (t.coeff 0)).coeff 0 = 0 by
      rw [coeff_sub,coeff_C_zero,sub_self])) 7
    rw [sub_pow_char _ _ (p:=7),← map_pow] at hx
    exact (pow_dvd_pow X (by decide : 6 ≤ 7)).trans hx
  rw [term₀,(he.mul (Agree.refl _)).coeff (by decide : 5 < 6),coeff_C_mul,coeff_sub,
    radial_coeff,pow_two,← conv_eq]
  norm_num [conv,acc,atIndex]
  ring

omit [CharP K 7] in
theorem second_term (t : K[X]) : term₁ t =
    4*t.coeff 0^6*t.coeff 3+24*t.coeff 0^5*t.coeff 1*t.coeff 2+
      20*t.coeff 0^4*t.coeff 1^3 := by
  rw [term₁,show t^5 = t^4*t by ring,← conv_eq,← conv_eq,← pow4_eq,pow_two]
  norm_num [conv,acc,atIndex,pow4,coeff_sub,coeff_C_mul,radial_coeff,← conv_eq]
  ring

omit [CharP K 7] in
theorem slots (hh : Head h.coeff) (ht : Agree 6 (t*h) (-drift 6 1 u v h)) :
    t.coeff 0 = 43*u ∧ t.coeff 1 = 44*v-8*u ∧ t.coeff 2 = 8*(u-v) ∧
    t.coeff 3 = -8*(u-v) ∧ t.coeff 4 = 8*(u-v) ∧ t.coeff 5 = -8*(u-v) := by
  have e₀ := ht.coeff (by decide : 0 < 6)
  have e₁ := ht.coeff (by decide : 0+1 < 6)
  have e₂ := ht.coeff (by decide : 1+1 < 6)
  have e₃ := ht.coeff (by decide : 2+1 < 6)
  have e₄ := ht.coeff (by decide : 3+1 < 6)
  have e₅ := ht.coeff (by decide : 4+1 < 6)
  rw [coeff_neg,drift_zero] at e₀
  rw [coeff_neg,drift_next] at e₁ e₂ e₃ e₄ e₅
  norm_num [← conv_eq,conv,acc,atIndex,hh.h₀,hh.h₁,hh.h₂,hh.h₃,hh.h₄,hh.h₅] at e₀ e₁ e₂ e₃ e₄ e₅
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linear_combination e₀
  · linear_combination e₁-e₀
  · linear_combination e₂-e₁+e₀
  · linear_combination e₃-e₂+e₁-e₀
  · linear_combination e₄-e₃+e₂-e₁+e₀
  linear_combination e₅-e₄+e₃-e₂+e₁-e₀

theorem condition (hh : Head h.coeff) (hm : MeanAt h u v z) (hv : v*z = 0) :
    u^5*(3*u^2*(u-v)^2+u^2*z-z^2) = 0 := by
  obtain ⟨t,ht,ha⟩ := hm
  obtain ⟨a,b,c,d,e,f⟩ := slots hh ht
  have hg := mean_expand ha
  have hp : (7:K) = 0 := CharP.cast_eq_zero K 7
  rw [first_term,second_term,a,b,c,d,e,f,show (43:K) = 1 by linear_combination 6*hp,
    show (44:K) = 2 by linear_combination 6*hp,
    show (8:K) = 1 by linear_combination hp] at hg
  linear_combination hg - (-7*u^7*z+u^5*z^2)*hp -
    (196*u^6 - 288*u^5*v + 160*u^4*v^2 - 12*u^4*z)*hv

theorem alternatives (hh : Head h.coeff) (hm : MeanAt h u v z) (hv : v*z = 0)
    (ha : u ≠ 0 ∨ v ≠ 0) :
    (v ≠ 0 ∧ z = 0 ∧ (u = 0 ∨ u = v)) ∨
    (u ≠ 0 ∧ v = 0 ∧ 3*u^4+u^2*z-z^2 = 0) := by
  have he := condition hh hm hv
  by_cases hv' : v = 0
  · have hu := ha.resolve_right (not_not.mpr hv')
    refine .inr ⟨hu,hv',?_⟩
    have hj := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 5 hu)
    rw [hv'] at hj
    linear_combination hj
  have hz := (mul_eq_zero.mp hv).resolve_left hv'
  refine .inl ⟨hv',hz,?_⟩
  by_cases hu : u = 0
  · exact .inl hu
  have hn : (3:K) ≠ 0 := char_ne 3 (by decide)
  rw [hz,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,sub_zero] at he
  right
  by_contra hn'
  exact (mul_ne_zero (pow_ne_zero 5 hu) (mul_ne_zero
    (mul_ne_zero hn (pow_ne_zero 2 hu)) (pow_ne_zero 2 (sub_ne_zero.mpr hn')))) he

omit [CharP K 7] in
theorem directions [CharP (ResidueField O) 7] [IsAlgClosed K] {plain : Bool}
    (x : Lifted O f g h u v z F G H U V Z)
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) plain)) :
    (V ≠ 0 ∧ Z = 0 ∧ (U = 0 ∨ U = V)) ∨
    (U ≠ 0 ∧ V = 0 ∧ 3*U^4+U^2*Z-Z^2 = 0) := by
  have hs := start (ResidueField O) plain
  obtain ⟨ha,hv⟩ := active x hh hs (far_ne _ _) (ends _ plain).2.2
  have hm := x.center.reduce x.root x.unit x.ru x.rv x.rz
  refine alternatives ?_ hm hv ha
  have he (i : ℕ) (hi : i < 49) := (x.root.coeff i).eq (hh i hi) rfl
  constructor
  · rw [he 0 (by decide),hs.h₀]
  · rw [he 1 (by decide),hs.h₁]
  · rw [he 2 (by decide),hs.h₂]
  · rw [he 3 (by decide),hs.h₃]
  · rw [he 4 (by decide),hs.h₄]
  rw [he 5 (by decide),hs.h₅]

end Single

end J2.ThreeNinetyOne.Eleven
