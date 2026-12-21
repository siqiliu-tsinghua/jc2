module

public import J2.ThreeNinetyOne.Eleven.ThirteenTrack

/-! # All 47 scaled entries vanish when the third multiplier has maximal pole -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed
namespace Jet

variable {δ : K} {ξ : Point K} {η : Point (ResidueField O)}
    {γ : Mode} {x : ℕ → ResidueField O}

variable [CharP (ResidueField O) 7]
    (y : Window O h p q d z a b A B D Z) (hn : (3*A+2*B)*Z ≠ 0)

include y hn

theorem high_pair (hs : Red O (u*a⁻¹) U) (hi : i < 10) :
    Red O (u*high2 h.coeff i) (U*reading A B D Z i) := by
  have ha : a ≠ 0 := fun ht => (y.poles hn).1 (ht ▸ O.zero_mem)
  have hv := sub_eq_zero.mp (y.link.two i hi)
  have he := hs.mul (y.read2 (by omega : i < 16))
  rw [hv,mul_assoc,inv_mul_cancel_left₀ ha] at he
  exact he

theorem high_zero [CharZero K] (hs : Red O (u*7) 0) (hi : i < 9) :
    Red O (u*high3 h.coeff i) 0 := by
  have hb : b ≠ 0 := fun ht => (y.poles hn).2 (ht ▸ O.zero_mem)
  have hu := y.beta.inv (by rwa [neg_mul,neg_ne_zero])
  have hv := sub_eq_zero.mp (y.link.three i hi)
  have he := (hs.mul hu).mul (y.read3 (by omega : i < 15))
  rw [hv,zero_mul,zero_mul] at he
  convert he using 1
  field_simp

def top (x : ℕ → K) (p q d z : K) (i : ℕ) :=
  if 5 ≤ i then x (i+2)
  else if i = 0 then x 0
  else if i < 3 then (x (i+1))^7
  else x 1 * reading p q d z (i-3)

variable [CharZero K]
    (hs : Scaled O h (point h) a⁻¹ δ x)

include hs

theorem top_vanish : ∀ i < 47, top x A B D Z i = 0 := by
  obtain ⟨f',g',c',e',w⟩ := y.origin
  let t := top x A B D Z
  have fr : Frame .top O (point h) (δ^7) 47 t := by
    refine hs.control.frame (by decide) (γ:=.top) (by trivial) hs.seven ?_ ?_
    · change x 2 ^ 7 = _
      simp [Point.value,left,five]
    change x 3 ^ 7 = _
    simp [Point.value,right,five]
  have hh : Match (Tracks fr) 49 (seed reference) h.coeff := by
    apply seeds fr y.root (anchored y.one y.first) hs.sixth
    intro j hj hk
    simpa only [t,top,ite_eq_left (by omega : 5 ≤ j-2),Nat.sub_add_cancel (by omega : 2 ≤ j)]
      using hs.others j hj hk
  have h7 : x 0 = 0 := by
    change t 0 = 0
    apply seven
    intro i hi
    apply apply_row w.sys (by omega) _ hh
    · omega
    · omega
    rw [phase,ite_eq_left (by omega : i < 47)]
  have h₇ : Red O (δ^7*7) 0 := h7 ▸ hs.seven
  apply full (x:=t)
  intro i hi
  refine apply_row w.sys (by omega) (by rw [phase,ite_eq_left hi]) hh ?_ ?_
  · intro _ j hj
    exact tracked_pair hj (fun i hi => y.high2_zero (by omega))
      (fun i hi => high_pair y hn hs.pole hi) rfl rfl
  intro _ j hj
  exact tracked_zero fr (y.high3_zero (by omega)) (high_zero y hn h₇ hj)

end Jet

end Thirteen

end J2.ThreeNinetyOne.Eleven
