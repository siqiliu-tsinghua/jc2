module

public import J2.ThreeNinetyOne.Eleven.SepticTallTrack
public import J2.ThreeNinetyOne.Eleven.SepticTallProof

/-! # A necessary velocity condition at exponent 21 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Single
namespace Tall

set_option maxHeartbeats 1500000 in
theorem heads (tall : Bool) :
    high2 (Septic.sample tall) 0 % 7 = 0 ∧ high3 (Septic.sample tall) 0 % 7 = 0 := by
  cases tall <;> decide +kernel

theorem zeros (K : Type*) [Field K] [CharP K 7] (tall : Bool) :
    high2 (Septic.model K tall) 0 = 0 ∧ high3 (Septic.model K tall) 0 = 0 := by
  have hr : Match (fun i : ℤ => fun x : K => (i:K) = x) 49
      (Septic.sample tall) (Septic.model K tall) := fun _ _ => rfl
  have T := cast_rules K
  constructor
  · rw [← T.far2 hr 0 (by decide),CharP.intCast_eq_intCast_mod K 7,Nat.cast_ofNat,
      (heads tall).1,Int.cast_zero]
  rw [← T.far3 hr 0 (by decide),CharP.intCast_eq_intCast_mod K 7,Nat.cast_ofNat,
    (heads tall).2,Int.cast_zero]

variable [CharP (ResidueField O) 7] {x : ℕ → ResidueField O}

theorem track_all (y : Lifted O f g h u v z F G H U V Z)
    (h₇ : h.coeff 7 = (lead true:K))
    (hh : Match (Red O) 49 h.coeff (Septic.model (ResidueField O) true))
    (h₂ : Pattern O true 10 (high2 h.coeff)) (h₃ : Pattern O true 9 (high3 h.coeff))
    (fr : Scale O (point h) d 54 x generators)
    (hr : ∀ i < 54, Red O (d*errors h (point h) i) (x i)) :
    ∀ i < 70, (i < 69 ∨ x 1 = 0) → Wide.Tracks fr (table i) 0 := by
  intro i hi ha
  have hh' := inputs hh y.unit fr hr
  have T := Wide.rules (L:=layout) fr
  unfold table
  split
  · have he := T.fourth hh' (23+i) (by omega)
    rw [pow4_eq,y.fourth.coeff (by omega),coeff_eq_zero_of_natDegree_lt (by
      have := y.df
      omega)] at he
    exact he
  split
  · have he := T.times (T.fourth hh') hh' (28+(i-26)) (by omega)
    rw [pow4_eq,conv_eq,← pow_succ,y.fifth.coeff (by omega),
      coeff_eq_zero_of_natDegree_lt (by have := y.dg; omega)] at he
    exact he
  split
  · obtain ⟨b,hb,he⟩ := h₂ (i-47) (by omega)
    have hz := (residue_rules O).far2 hh 0 (by decide)
    rw [(zeros _ true).1] at hz
    have hd := times_ratio (L:=layout) fr (by decide : 52 < 54) hz (hr 52 (by decide)) hb
    have ht := T.sub (T.far2 hh' (i-47) (by omega)) hd
    rw [he,sub_self] at ht
    exact ht
  split
  · obtain ⟨b,hb,he⟩ := h₃ (i-57) (by omega)
    have hz := (residue_rules O).far3 hh 0 (by decide)
    rw [(zeros _ true).2] at hz
    have hd := times_ratio (L:=layout) fr (by decide : 53 < 54) hz (hr 53 (by decide)) hb
    have ht := T.sub (T.far3 hh' (i-57) (by omega)) hd
    rw [he,sub_self] at ht
    exact ht
  by_cases hn : i = 69
  · subst i
    exact Wide.axis fr (by decide : 3 < 54) (mixed fr (ha.resolve_left (by decide)))
  obtain ⟨hl,he⟩ := fixes h₇ (by omega : 66 ≤ i) (by omega)
  exact Wide.axis fr hl ((hr _ hl).of_eq_zero (by rw [he,mul_zero]))

variable [IsAlgClosed K] [CharZero K]

theorem impossible (y : Lifted O f g h u v z F G H U V Z)
    (h₇ : h.coeff 7 = (lead true:K))
    (hh : Match (Red O) 49 h.coeff (Septic.model (ResidueField O) true))
    (h₂ : Pattern O true 10 (high2 h.coeff)) (h₃ : Pattern O true 9 (high3 h.coeff)) :
    False := by
  obtain ⟨d,x,hr,i,hi,hx⟩ := nontrivial (errors h (point h)) (by decide : 0 < 54) rfl O
  have fr := frame hh hr
  exact hx (trivial_kernel (window fr) (track_all y h₇ hh h₂ h₃ fr hr) i hi)

theorem velocity (y : Lifted O f g h u v z F G H U V Z)
    (hf : F = Good.linear 1^21) : V = 0 := by
  by_contra hv
  obtain ⟨f',g',h',v',z',F',G',H',y',h₇,hh⟩ := Septic.normalize (tall:=true) y hf
  obtain ⟨h₂,h₃⟩ := patterns y' hh hv
  exact impossible y' h₇ hh h₂ h₃

end Tall

end Septic

end J2.ThreeNinetyOne.Eleven
