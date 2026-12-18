module

public import J2.Seven348.Triple.Conjugate
public import J2.Good.Horner
public import J2.TwoTwentyEight.Angular

/-! # Values and ramification at the prime seventeen -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

open Check Good IsLocalRing OneSixtyEight.Seven TwoTwentyEight.Angular

namespace Conjugate

variable {K : Type*} [Field K] {A : ValuationSubring K} {x b : K} {σ : ℕ → K}

def divided {T : Type*} [CommRing T] (x b : T) : T :=
  169*(x^4+x^3*b+x^2*b^2+x*b^3+b^4)-5044*(x^3+x^2*b+x*b^2+b^3)+
    3472*(x^2+x*b+b^2)-39600*(x+b)+59904

theorem divided_red {y c : ResidueField A} (hx : Red A x y) (hb : Red A b c) :
    Red A (divided x b) (divided y c) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hb
  refine ⟨divided u v,?_,?_⟩
  · change A.subtype (divided u v) = divided (A.subtype u) (A.subtype v)
    simp only [divided,map_sub,map_mul,map_add,map_pow,map_ofNat]
  simp only [divided,map_sub,map_mul,map_add,map_pow,map_ofNat]

theorem angle [CharZero K] [CharP (ResidueField A) 17]
    (hm : Packed.monicVal (169*b) terms = 0) (hb : Red A b 7) (hn : b ≠ x)
    (hx : Horner.val x angleCoef = 0) : Red A x 8 := by
  obtain ⟨y,hy,_⟩ := Horner.reduce_root (A := A) hx (by
    norm_num [angleCoef,Horner.val]
    change (169:ResidueField A) ≠ 0
    rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 17]; decide)
  have hd : divided x b = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (169^4:K) ≠ 0) (sub_ne_zero.mpr hn))
    norm_num [terms,Packed.monicVal] at hm
    norm_num [angleCoef,Horner.val] at hx
    unfold divided
    linear_combination hm-169^4*hx
  have he := (divided_red hy hb).of_eq_zero hd
  have hz : (17:ResidueField A) = 0 := CharP.cast_eq_zero _ 17
  have hv : (y-8)^4 = 0 := by
    apply mul_left_cancel₀ (show (169:ResidueField A) ≠ 0 by
      rw [← Nat.cast_ofNat,Ne,CharP.cast_eq_zero_iff _ 17]; decide)
    unfold divided at he
    linear_combination he-(91*y^3-5203*y^2+8331*y-121395)*hz
  rwa [sub_eq_zero.mp (eq_zero_of_pow_eq_zero hv)] at hy

def remainder : List ℤ :=
  [5994998562816,-1681363906560,1057524329088,203113864704,178100319072]

theorem product [CharZero K] {u v : K} (hx : Horner.val x angleCoef = 0)
    (hu : Horner.val x [377028]*u+Horner.val x p7Coef = 0)
    (hv : Horner.val x [111712]*v+Horner.val x q10Coef = 0) :
    Horner.val x [547541175168]*(u*v/17)+Horner.val x remainder = 0 := by
  norm_num [angleCoef,p7Coef,q10Coef,remainder,Horner.val] at hx hu hv ⊢
  apply mul_left_cancel₀ (by norm_num : (17:K) ≠ 0)
  linear_combination 13*111712*v*hu -
    13*(604800-14616*x+118512*x^2-94016*x^3+3211*x^4)*hv+
    (-2629809*x^3+66068860*x^2-231973248*x-733825416)*hx

theorem marks [CharZero K] [CharP (ResidueField A) 17]
    (hm : Packed.monicVal (169*b) terms = 0) (hb : Red A b 7) (hn : b ≠ value σ 257)
    (h : Frame σ) (he : value σ 257 = value σ 263) :
    Red A (value σ 257) 8 ∧ Red A (value σ 71) (-2) ∧
    Red A (value σ 101*value σ 197/17) 7 := by
  have hs := saturated h he
  have ht := hs.identity angle_ok
  rw [Horner.encode_eval] at ht
  have hz := angle hm hb hn ht
  have h₁ := hs.identity p1_ok
  have h₂ := hs.identity p7_ok
  have h₃ := hs.identity q10_ok
  rw [Horner.linear_eval] at h₁ h₂ h₃
  have hd : Red A (value σ 257) (8:ℕ) := by simpa using hz
  have hp := Horner.solve (by decide : Nat.Prime 17) hd (s := 15) h₁
    (by decide +kernel) (by decide +kernel)
  have hq := Horner.solve (by decide : Nat.Prime 17) hd (s := 7) (product ht h₂ h₃)
    (by decide +kernel) (by decide +kernel)
  have hh : (15:ResidueField A) = -2 := by
    have : (17:ResidueField A) = 0 := CharP.cast_eq_zero _ 17
    linear_combination this
  exact ⟨hz,by simpa [hh] using hp,by simpa using hq⟩

end Conjugate

end J2.Seven348.Triple
