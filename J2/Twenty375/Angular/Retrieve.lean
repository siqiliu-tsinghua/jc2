module

public import J2.Twenty375.Signal
public import J2.Twenty375.Angular.Integral
public import J2.Twenty375.Angular.Stable
public import J2.Good.Horner

/-! # The invariant on a ninefold child before and after specialization -/

@[expose] public section
noncomputable section
namespace J2.Twenty375
open Polynomial GD Ninefold

namespace Angular

variable {K : Type*} [Field K] {F G D U : K[X]} {c t : K} {i j m p : ℕ}

open Good IsLocalRing

variable {O : ValuationSubring K} {A B U₀ : O[X]} {u J v : K}
    {f g : K[X]}

def invariant (u J v : K) := (v/u)^11/(J/u^5/22)^3

theorem red_div {a b : K} {x y : ResidueField O}
    (ha : Red O a x) (hb : Red O b y) (hy : y ≠ 0) : Red O (a/b) (x/y) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact ha.mul (hb.inv hy)

variable [CharZero K]

omit [CharZero K] in
private theorem quotient (h : Corner f g J) (hm : Model A B)
    (hf : A.map O.subtype = Good.dilate t f) (hg : B.map O.subtype = Good.dilate t g)
    (hu : Root U₀ A B)
    (hr : ∀ l, Agree 7 g (f*l) → v = u*l.coeff 6) :
    v*t^6 = u*O.subtype (U₀.coeff 6) := by
  obtain ⟨l,hl⟩ := Good.quotient_jet (by rw [coeff_zero_eq_eval_zero,h.left]) 7 g
  have he := (hu.quotient.lower (by decide : 7 ≤ 22)).map O.subtype
  rw [Polynomial.map_mul,hg,hf] at he
  have ht : Agree 7 (Good.dilate t (l*f)) (Good.dilate t g) := Good.agree_stretch hl t
  rw [map_mul] at ht
  have hh := he.trans ht.symm
  have hn : (Good.dilate t f).eval 0 ≠ 0 := by
    rw [← hf,← coeff_zero_eq_eval_zero,coeff_map,hm.left,map_one]; exact one_ne_zero
  rw [Agree,← sub_mul,mul_comm _ (Good.dilate t f),xpow_cancel hn] at hh
  have hc := Agree.coeff hh (by decide : 6 < 7)
  rw [coeff_map,Good.coeff_dilate] at hc
  rw [hr l (by rw [mul_comm]; exact hl.symm),hc,mul_assoc]


private theorem scale (hu : u ≠ 0) (ht : t ≠ 0)
    {c e : K} (hv : v*t^6 = u*c) (he : 22*e = J/u^5*t^22) :
    invariant u J v = c^11/e^3 := by
  have hc : c = (v/u)*t^6 := by rw [← mul_right_inj' hu,← hv]; field_simp
  have hd : e = (J/u^5/22)*t^22 := by
    rw [← mul_right_inj' (by norm_num : (22:K) ≠ 0),he]
    ring
  rw [hc,hd,mul_pow,mul_pow,← pow_mul,← pow_mul,
    show 6*11 = 22*3 by decide,mul_div_mul_right _ _ (pow_ne_zero _ ht)]
  rfl

theorem retrieve [IsAlgClosed K] (h : Signal u J v)
    (O : ValuationSubring K) [CharP (ResidueField O) 53] :
    ∃ r, Red O (invariant u J v) r ∧ r ≠ 0 ∧ iterateFrobenius (ResidueField O) 53 13 r = r := by
  obtain ⟨hu,_,f,g,hw,hr⟩ := h
  obtain ⟨t,A,B,ht,hf,hg,hm,ha,hb⟩ := integral hw O
  obtain ⟨V,hV⟩ := hm.root
  have hh : Model (A.map (residue O)) (B.map (residue O)) := by
    refine ⟨ha.le,hb.le,?_,?_,?_⟩
    · rw [coeff_map,hm.left,map_one]
    · rw [coeff_map,hm.right,map_one]
    simpa only [Polynomial.map_pow] using hm.agree.map (residue O)
  obtain ⟨hv,he,hs⟩ := fixed hh (hV.map (residue O)) ha hb
  rw [coeff_map] at hv hs
  rw [← NinePair.map_defect] at he hs
  have ht' : 22*O.subtype (NinePair.defect A B) = J/u^5*t^22 := by
    rw [NinePair.map_defect,hf,hg,NinePair.defect,← map_pow,← map_pow,← map_sub,
      Good.coeff_dilate,← mul_assoc,← NinePair.defect,NinePair.defect_eq hw]
  rw [scale hu ht (quotient hw hm hf hg hV hr) ht']
  have hx (w : O) : Red O (O.subtype w) (residue O w) := ⟨w,rfl,rfl⟩
  exact ⟨_,red_div ((hx _).pow 11) ((hx _).pow 3) (pow_ne_zero 3 he),
    div_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ he),hs⟩

end Angular

end J2.Twenty375
