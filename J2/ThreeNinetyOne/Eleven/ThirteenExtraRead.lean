module

public import J2.ThreeNinetyOne.Eleven.ThirteenFinal
public import J2.ThreeNinetyOne.Eleven.ThirteenExtraProof

/-! # Read the last coordinate from the degree 98 identity -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed
namespace Jet.Last

theorem smallF_tail : ∀ i : Fin 99, 23 ≤ i.val → smallF i = [] := by decide +kernel

theorem smallG_tail : ∀ i : Fin 99, 28 ≤ i.val → smallG i = [] := by decide +kernel

variable [CharP (ResidueField O) 7] {δ : K} {ξ : Point K} {x : ℕ → ResidueField O}
    {fr : Frame .cube O ξ (δ^6) 3 x}
    (hd : δ ≠ 0) (hs : Red O δ⁻¹ 0) (h0 : x 0 = 0) (h1 : x 1 = 0)
include hd hs h0 h1

theorem first (y : Setup O f g h u v z c e U V Z)
    (hh : Match (Tracks fr) 49 (compact reference) h.coeff) :
    Match (Tracks fr) 99 (compact smallF) f.coeff := by
  intro i hi
  by_cases hj : i < 23
  · have ht := (rules fr).fourth hh i (by omega)
    rw [pow4_eq,y.fourth.coeff (by omega : i < 49)] at ht
    apply refresh hd hs h0 h1 ht
    have he := entries ⟨i,by omega⟩
    change Reads (check i) 0 at he
    simp only [check,ite_eq_left hj] at he
    exact he
  rw [coeff_eq_zero_of_natDegree_lt (y.df.trans_lt (by omega : 22 < i)),compact,
    show smallF i = [] from smallF_tail ⟨i,hi⟩ (by change 23 ≤ i; omega)]
  exact fixed fr rfl

theorem second (y : Setup O f g h u v z c e U V Z)
    (hh : Match (Tracks fr) 49 (compact reference) h.coeff) :
    Match (Tracks fr) 99 (compact smallG) g.coeff := by
  intro i hi
  by_cases hj : i < 28
  · have ht := (rules fr).times ((rules fr).fourth hh) hh i (by omega)
    rw [pow4_eq,conv_eq,← pow_succ,show 4+1 = 5 from rfl,y.fifth.coeff (by omega : i < 49)] at ht
    apply refresh hd hs h0 h1 ht
    have he := entries ⟨i+23,by omega⟩
    change Reads (check (i+23)) 0 at he
    simp only [check,ite_eq_right (by omega : ¬ i+23 < 23),
      ite_eq_left (by omega : i+23 < 51),Nat.add_sub_cancel] at he
    exact he
  rw [coeff_eq_zero_of_natDegree_lt (y.dg.trans_lt (by omega : 27 < i)),compact,
    show smallG i = [] from smallG_tail ⟨i,hi⟩ (by change 28 ≤ i; omega)]
  exact fixed fr rfl

theorem power (hg : Match (Tracks fr) 99 (compact smallG) g.coeff) :
    Match (Tracks fr) 50 (compact smallW) (g^7).coeff := by
  intro i hi
  have ht := (rules fr).times ((rules fr).sixth hg) hg i (by omega)
  rw [pow6_eq,conv_eq,← pow_succ,show 6+1 = 7 from rfl] at ht
  apply refresh hd hs h0 h1 ht
  have he := entries ⟨i+51,by omega⟩
  change Reads (check (i+51)) 0 at he
  simp only [check,ite_eq_right (by omega : ¬ i+51 < 23),
    ite_eq_right (by omega : ¬ i+51 < 51),ite_eq_left (by omega : i+51 < 101),
    Nat.add_sub_cancel] at he
  exact he

theorem shifted_sub (hf : Match (Tracks fr) 99 (compact smallF) f.coeff)
    (hg : Match (Tracks fr) 99 (compact smallG) g.coeff) (hw : f^5-g^4 = X^49*w) :
    Match (Tracks fr) 50 (compact smallP) w.coeff := by
  intro i hi
  apply refresh hd hs h0 h1 (sub_track hf hg hw hi)
  have he := entries ⟨i+101,by omega⟩
  change Reads (check (i+101)) 0 at he
  simp only [check,ite_eq_right (by omega : ¬ i+101 < 23),
    ite_eq_right (by omega : ¬ i+101 < 51),ite_eq_right (by omega : ¬ i+101 < 101),
    Nat.add_sub_cancel] at he
  exact he

theorem zero (y : Setup O f g h u v z c e U V Z)
    (hh : Match (Tracks fr) 49 (compact reference) h.coeff) : x 2 = 0 := by
  have hdiv : X^49 ∣ f^5-g^4 := by
    have he := y.fourth.symm.pow 5
    rw [← pow_mul,show 4*5 = 5*4 from rfl,pow_mul] at he
    exact he.trans (y.fifth.pow 4)
  obtain ⟨w,hw⟩ := hdiv
  have hf := first hd hs h0 h1 y hh
  have hg := second hd hs h0 h1 y hh
  have hw' := power hd hs h0 h1 hg
  have hp := shifted_sub hd hs h0 h1 hf hg hw
  have hf' : Match (Tracks fr) 50 (compact smallF) f.coeff := fun i hi => hf i (by omega)
  have hg' : Match (Tracks fr) 50 (compact smallG) g.coeff := fun i hi => hg i (by omega)
  have ht := final_track hf' hg' hw' hp
  rw [final_eq f g w hw,y.extra] at ht
  have hr := read ht h0 h1 cubic
  exact (mul_eq_zero.mp (hr.of_eq_zero (mul_zero _))).resolve_left (char_ne 6 (by decide))

end Jet.Last

end Thirteen

end J2.ThreeNinetyOne.Eleven
