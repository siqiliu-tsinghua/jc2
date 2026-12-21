module

public import J2.ThreeNinetyOne.Eleven.SepticDivided
public import J2.ThreeNinetyOne.Eleven.SepticImage

/-! # First variations of the divided third response and the mean equation -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Moment

section

variable {R S : Type*} [NatCast R] [Add R] [Sub R] [Mul R]
    [NatCast S] [Add S] [Sub S] [Mul S]

def terms (a : ℕ → R) (i : ℕ) : R :=
  let b := conv a a
  if i = 0 then conv (conv (pow6 a) a) (fun j => b j-der b j) 5
  else if i = 1 then
    conv (conv (pow4 a) a) (fun j => ((3:ℕ):R)*der b j-((2:ℕ):R)*b j) 3
  else ((6:ℕ):R)*pow4 a 0*a 1

def observe (h : ℕ → R) (w : R) (i : ℕ) :=
  if i < 9 then high3 h i
  else if i < 18 then low3 h ((1:ℕ):R) w ((0:ℕ):R) (3+(i-9))
  else if i < 27 then low3 h ((1:ℕ):R) w ((1:ℕ):R) (3+(i-18))
  else terms (meanAux h ((1:ℕ):R) w 6) (i-27)

theorem terms_match {P : R → S → Prop} {r : ℕ → R} {s : ℕ → S}
    (T : Rules P) (hr : Match P 6 r s) (i : ℕ) : P (terms r i) (terms s i) := by
  have hb := T.times hr hr
  have hd := T.derivative hb
  unfold terms
  dsimp only
  split
  · exact T.times (T.times (T.sixth hr) hr) (fun j hj => T.sub (hb _ hj) (hd _ hj)) 5 (by decide)
  split
  · exact T.times (T.times (T.fourth hr) hr) (fun j hj =>
      T.sub (T.mul (T.num _) (hd _ hj)) (T.mul (T.num _) (hb _ hj))) 3 (by decide)
  exact T.mul (T.mul (T.num _) (T.fourth hr 0 (by decide))) (hr 1 (by decide))

theorem preserve {P : R → S → Prop} {r : ℕ → R} {s : ℕ → S} {b : R} {B : S}
    (T : Rules P) (hr : Match P 49 r s) (hb : P b B) :
    Match P 30 (observe r b) (observe s B) := by
  intro i hi
  unfold observe
  split
  · exact T.far3 hr i (by omega)
  split
  · exact T.third (by decide) hr (T.num 1) hb (T.num 0) _ (by omega)
  split
  · exact T.third (by decide) hr (T.num 1) hb (T.num 1) _ (by omega)
  exact terms_match T (fun _ hj => T.recursion 6 hr (T.num 1) hb _ (by omega)) _

end

theorem terms_eq (t : K[X]) :
    terms t.coeff 0 = Single.term₀ t ∧ terms t.coeff 1 = Single.term₁ t ∧
    terms t.coeff 2 = 6*t.coeff 0^4*t.coeff 1 := by
  have h₂ : conv t.coeff t.coeff = (t^2).coeff := by rw [conv_eq,pow_two]
  have hd : (fun j => (t^2).coeff j - der (t^2).coeff j) = (t^2-GD.radial (t^2)).coeff := by
    funext i
    rw [der_eq,coeff_sub]
  have he : (fun j => ((3:ℕ):K)*der (t^2).coeff j-((2:ℕ):K)*(t^2).coeff j) =
      (C 3*GD.radial (t^2)-C 2*t^2).coeff := by
    funext i
    rw [der_eq,coeff_sub,coeff_C_mul,coeff_C_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  simp only [terms,↓reduceIte,show ¬ (1:ℕ) = 0 by decide,show ¬ (2:ℕ) = 0 by decide,
    show ¬ (2:ℕ) = 1 by decide,h₂,hd,he,pow6_eq,pow4_eq,conv_eq,← pow_succ,
    Single.term₀,Single.term₁]
  simp [coeff_zero_eq_eval_zero]

theorem vanish (y : Lifted O f g h u v z F G H U V Z) :
    let t := observe h.coeff (v/u)
    u^4*t 27 + u^2*z*t 28 - z^2*t 29 = 0 := by
  have hu := y.nonzero
  have hm := y.center.scale 1 u⁻¹ 1
  rw [map_one,one_mul,dilate_one,inv_mul_cancel₀ hu,mul_one,inv_mul_eq_div] at hm
  obtain ⟨t,ht,ha⟩ := hm
  have hr : Match Eq 6 (meanAux h.coeff 1 (v/u) 6) t.coeff :=
    fun _ hi => meanAux_eq y.unit ht hi hi
  have he := terms_match (eq_rules K) hr
  have hg := Single.mean_expand ha
  change u^4*terms (meanAux h.coeff ((1:ℕ):K) (v/u) 6) 0 +
    u^2*z*terms (meanAux h.coeff ((1:ℕ):K) (v/u) 6) 1 -
    z^2*terms (meanAux h.coeff ((1:ℕ):K) (v/u) 6) 2 = 0
  rw [Nat.cast_one,he 0,he 1,he 2,(terms_eq t).1,(terms_eq t).2.1,(terms_eq t).2.2]
  field_simp at hg
  linear_combination hg

end Moment

end Septic

end J2.ThreeNinetyOne.Eleven
