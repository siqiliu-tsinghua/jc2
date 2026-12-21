module

public import J2.ThreeNinetyOne.Eleven.TangentEnd

/-! # The quadratic term of the missing coefficient -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Single

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

def term₀ (t : K[X]) := (t^7*(t^2-GD.radial (t^2))).coeff 5

def term₁ (t : K[X]) := (t^5*(C 3*GD.radial (t^2)-C 2*t^2)).coeff 3

theorem mean_expand (hm : missingMean t z) :
    term₀ t + z*term₁ t - 6*z^2*t.coeff 0^4*t.coeff 1 = 0 := by
  let a := GD.radial (t^2)
  have hd : GD.radial (weight t z) = a-2*C z*X^2 := by
    simp only [weight,a,GD.radial,map_sub,derivative_C_mul,derivative_pow,derivative_X,
      map_ofNat,Nat.cast_ofNat]
    ring
  let b := t^3*a
  have hb : b.coeff 1 = 2*t.coeff 0^4*t.coeff 1 := by
    rw [show b = t^3*GD.radial (t^2) from rfl,mul_coeff_one,
      radial_coeff,radial_coeff,Nat.cast_zero,Nat.cast_one,
      coeff_zero_eq_eval_zero (p:=t^3),eval_pow,← coeff_zero_eq_eval_zero,pow_two,mul_coeff_one]
    ring
  let d := t*C z^3*(2*t^2+a-C z*X^2)
  have he : t*weight t z^3*(weight t z-GD.radial (weight t z)) =
      t^7*(t^2-a)+C z*(X^2*(t^5*(C 3*a-C 2*t^2)))-C (3*z^2)*(X^4*b)+X^6*d := by
    rw [hd]
    simp only [weight,b,d,map_mul,map_pow,map_ofNat]
    ring
  have hv : (t*weight t z^3*(weight t z-GD.radial (weight t z))).coeff 5 = 0 := hm
  rw [he,coeff_add,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,
    coeff_X_pow_mul',coeff_X_pow_mul',coeff_X_pow_mul'] at hv
  norm_num only [Nat.reduceLeDiff,↓reduceIte,Nat.reduceSub] at hv
  change term₀ t + z * term₁ t - _ * b.coeff 1 + 0 = 0 at hv
  rw [hb] at hv
  linear_combination hv

theorem mean_integral (hh : RedPoly O h H) (hu : h.coeff 0 = 1)
    (hr : Red O a A) (hs : Red O b B) (hm : MeanAt h a b z) :
    ∃ t T, RedPoly O t T ∧ Agree 6 (T*H) (-drift 6 1 A B H) ∧ missingMean t z := by
  obtain ⟨t,ht,ha⟩ := hm
  have hg := (red_drift hh hr hs 6 1).neg
  obtain ⟨h',hh',hH⟩ := hh
  obtain ⟨d,hd,hd'⟩ := hg
  have hx : h'.coeff 0 = 1 := O.subtype_injective (by
    rw [← coeff_map,hh',hu,map_one])
  obtain ⟨T,hT⟩ := integral_jet O.subtype hx (u:=t) (q:=6) (g:=d) (by
    rw [hh',hd]; exact ht)
  have hy : RedPoly O (T.map O.subtype) (T.map (residue O)) := ⟨T,rfl,rfl⟩
  exact ⟨_,_,hy,(hy.mul ⟨h',hh',hH⟩).agree ⟨d,hd,hd'⟩
    ((hT.mul (Agree.refl h)).trans ht),ha.congr hT⟩

theorem top_term {T : Polynomial (ResidueField O)}
    (ht : RedPoly O t T) (hz : Red O z Z) (hd : d ≠ 0) (hs : Red O d 0)
    (hm : missingMean t ((d⁻¹)^2*z)) : 6*Z^2*T.coeff 0^4*T.coeff 1 = 0 := by
  have h0 : Red O (term₀ t) (term₀ T) :=
    ((ht.pow 7).mul ((ht.pow 2).sub (ht.pow 2).radial)).coeff 5
  have h1 : Red O (term₁ t) (term₁ T) :=
    ((ht.pow 5).mul (((Red.ofNat O 3).const.mul (ht.pow 2).radial).sub
      ((Red.ofNat O 2).const.mul (ht.pow 2)))).coeff 3
  have hg := mean_expand hm
  have eq : d^4*term₀ t + d^2*z*term₁ t - 6*z^2*t.coeff 0^4*t.coeff 1 = 0 := by
    field_simp at hg
    linear_combination hg
  have hr := (((hs.pow 4).mul h0).add (((hs.pow 2).mul hz).mul h1)).sub
    ((((Red.ofNat O 6).mul (hz.pow 2)).mul ((ht.coeff 0).pow 4)).mul (ht.coeff 1))
  simpa using hr.of_eq_zero eq

theorem guard (x : Lifted O f g h u v z F G H U V Z)
    (hd : d ≠ 0) (hs : Red O d 0) (ha : Red O a A) (hb : Red O b B)
    (hu : u = d*a) (hv : v = d*b) :
    6*Z^2*(43*A)^4*(44*B-8*A*H.coeff 1) = 0 := by
  have hy := x.center.scale 1 d⁻¹ 1
  simp only [map_one,one_mul,mul_one,Tangent.dilate_one,hu,hv,inv_mul_cancel_left₀ hd] at hy
  obtain ⟨t,T,ht,hl,hm⟩ := mean_integral x.root x.unit ha hb hy
  have h₀ := (x.root.coeff 0).eq (Red.one O) x.unit
  have t₀ : T.coeff 0 = 43*A := by
    have he := hl.coeff (by decide : 0 < 6)
    rw [mul_coeff_zero,coeff_neg,drift_zero,h₀,Nat.cast_one] at he
    linear_combination he
  have t₁ : T.coeff 1 = 44*B-8*A*H.coeff 1 := by
    have he := hl.coeff (by decide : 0+1 < 6)
    rw [mul_coeff_one,coeff_neg,drift_next,h₀,t₀,Nat.cast_zero,Nat.cast_one] at he
    linear_combination he
  rw [← t₀,← t₁]
  exact top_term ht x.rz hd hs hm

end Single

end J2.ThreeNinetyOne.Eleven
