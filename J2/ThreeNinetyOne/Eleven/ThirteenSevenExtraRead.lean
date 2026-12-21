module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenExtraProof

/-! # Relating the intermediate coefficients at weight eighteen to the original polynomial identity -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed
namespace Seven.Last

theorem smallF_tail : ∀ i : Fin 99, 23 ≤ i.val → smallF i = [] := by decide +kernel

theorem smallG_tail : ∀ i : Fin 99, 28 ≤ i.val → smallG i = [] := by decide +kernel

variable [CharP (ResidueField O) 7] {δ : K} {ξ : Point K} {x : ℕ → ResidueField O}
    {fr : Frame 18 O ξ (δ^18) 1 (fun _ => 0)}
    (hd : δ ≠ 0) (hs : Red O δ⁻¹ 0)
include hd hs

theorem first (y : Setup O f g h u v z c e U V Z)
    (hh : Match (Tracks fr) 49 compact h.coeff) :
    Match (Tracks fr) 99 (block smallF) f.coeff := by
  intro i hi
  by_cases hj : i < 23
  · have ht := (rules fr).fourth hh i (by omega)
    rw [pow4_eq,y.fourth.coeff (by omega : i < 49)] at ht
    apply refresh hd hs ht
    have he := entries ⟨i,by omega⟩
    change Quiet 18 (check i) at he
    simp only [check,ite_eq_left hj] at he
    exact he
  rw [coeff_eq_zero_of_natDegree_lt (y.df.trans_lt (by omega : 22 < i)),block,
    show smallF i = [] from smallF_tail ⟨i,hi⟩ (by change 23 ≤ i; omega)]
  exact fixed fr rfl

theorem second (y : Setup O f g h u v z c e U V Z)
    (hh : Match (Tracks fr) 49 compact h.coeff) :
    Match (Tracks fr) 99 (block smallG) g.coeff := by
  intro i hi
  by_cases hj : i < 28
  · have ht := (rules fr).times ((rules fr).fourth hh) hh i (by omega)
    rw [pow4_eq,conv_eq,← pow_succ,show 4+1 = 5 from rfl,y.fifth.coeff (by omega : i < 49)] at ht
    apply refresh hd hs ht
    have he := entries ⟨i+23,by omega⟩
    change Quiet 18 (check (i+23)) at he
    simp only [check,ite_eq_right (by omega : ¬ i+23 < 23),
      ite_eq_left (by omega : i+23 < 51),Nat.add_sub_cancel] at he
    exact he
  rw [coeff_eq_zero_of_natDegree_lt (y.dg.trans_lt (by omega : 27 < i)),block,
    show smallG i = [] from smallG_tail ⟨i,hi⟩ (by change 28 ≤ i; omega)]
  exact fixed fr rfl

theorem power (hg : Match (Tracks fr) 99 (block smallG) g.coeff) :
    Match (Tracks fr) 50 (block smallW) (g^7).coeff := by
  intro i hi
  have ht := (rules fr).times ((rules fr).sixth hg) hg i (by omega)
  rw [pow6_eq,conv_eq,← pow_succ,show 6+1 = 7 from rfl] at ht
  apply refresh hd hs ht
  have he := entries ⟨i+51,by omega⟩
  change Quiet 18 (check (i+51)) at he
  simp only [check,ite_eq_right (by omega : ¬ i+51 < 23),
    ite_eq_right (by omega : ¬ i+51 < 51),ite_eq_left (by omega : i+51 < 101),
    Nat.add_sub_cancel] at he
  exact he

theorem shifted_sub (hf : Match (Tracks fr) 99 (block smallF) f.coeff)
    (hg : Match (Tracks fr) 99 (block smallG) g.coeff) (hw : f^5-g^4 = X^49*w) :
    Match (Tracks fr) 50 (block smallP) w.coeff := by
  intro i hi
  apply refresh hd hs (sub_track hf hg hw hi)
  have he := entries ⟨i+101,by omega⟩
  change Quiet 18 (check (i+101)) at he
  simp only [check,ite_eq_right (by omega : ¬ i+101 < 23),
    ite_eq_right (by omega : ¬ i+101 < 51),ite_eq_right (by omega : ¬ i+101 < 101),
    Nat.add_sub_cancel] at he
  exact he

theorem two_parts
    (hf : Match (Tracks fr) 50 (block smallF) f.coeff)
    (hg : Match (Tracks fr) 50 (block smallG) g.coeff)
    (hw : Match (Tracks fr) 50 (block smallW) (g^7).coeff)
    (hp : Match (Tracks fr) 50 (block smallP) w.coeff) :
    Tracks fr (input sumTerm (lit 0) - input prTerm (lit 0))
      (Jet.Last.finalRow f.coeff g.coeff (g^7).coeff w.coeff) := by
  let T := rules fr
  have ht := T.times (T.sixth hw) (T.times hg hg)
  have hu : Match (Tracks fr) 50 (fun i => ((2:ℕ):Layer)*block smallG i-der (block smallG) i)
      (fun i => ((2:ℕ):K)*g.coeff i-der g.coeff i) :=
    fun i hi => T.sub (T.mul (T.num 2) (hg i hi)) (T.derivative hg i hi)
  have h1 := refresh hd hs (T.times hp (T.times hu ht) 49 (by decide)) sum_part
  have h2 := refresh hd hs
    (T.mul (hp 0 (by decide)) (T.times (T.fourth hf) ht 49 (by decide))) pr_part
  exact h1.sub h2

theorem last_row (y : Setup O f g h u v z c e U V Z)
    (hh : Match (Tracks fr) 49 compact h.coeff) :
    Tracks fr (input sumTerm (lit 0) - input prTerm (lit 0)) 0 := by
  have hdiv : X^49 ∣ f^5-g^4 := by
    have he := y.fourth.symm.pow 5
    rw [← pow_mul,show 4*5 = 5*4 from rfl,pow_mul] at he
    exact he.trans (y.fifth.pow 4)
  obtain ⟨w,hw⟩ := hdiv
  have hf := first hd hs y hh
  have hg := second hd hs y hh
  have hw' := power hd hs hg
  have hp := shifted_sub hd hs hf hg hw
  have hf' : Match (Tracks fr) 50 (block smallF) f.coeff := fun i hi => hf i (by omega)
  have hg' : Match (Tracks fr) 50 (block smallG) g.coeff := fun i hi => hg i (by omega)
  have ht := two_parts hd hs hf' hg' hw' hp
  rw [Jet.Last.final_eq f g w hw,y.extra] at ht
  exact ht

end Seven.Last

end Thirteen

end J2.ThreeNinetyOne.Eleven
