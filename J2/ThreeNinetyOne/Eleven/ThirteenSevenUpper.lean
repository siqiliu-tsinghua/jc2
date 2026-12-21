module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenTrack

/-! # Vanishing of the top layer and the seventh power of the second coordinate -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed
namespace Seven

variable {δ : K} {ξ : Point K} {η : Point (ResidueField O)}
    {γ : Mode} {x : ℕ → ResidueField O}

variable [CharP (ResidueField O) 7]
    (y : Window O h p q d z a b A B D Z) (hn : a ≠ 0)

include y hn

theorem high_pair (hs : Red O (u*a⁻¹) U) (hi : i < 10) :
    Red O (u*high2 h.coeff i) (U*Jet.reading A B D Z i) := by
  have hv := sub_eq_zero.mp (y.link.two i hi)
  have he := hs.mul (y.read2 (by omega : i < 16))
  rw [hv,mul_assoc,inv_mul_cancel_left₀ hn] at he
  exact he

def top (x : ℕ → K) (p q d z : K) (i : ℕ) :=
  if 4 ≤ i then x (i+3)
  else if i = 0 then x 0
  else if i = 1 then coeffs (tuple x) rise
  else x 1 * Jet.reading p q d z (i-2) - coeffs (tuple x) (drift (6-i))

variable [CharZero K]
    (hs : Scaled O h (point h) a⁻¹ b⁻¹ δ x)

include hs

theorem top_vanish : ∀ i < 46, top x A B D Z i = 0 := by
  obtain ⟨f',g',c',e',w⟩ := y.origin
  let t := top x A B D Z
  have fr : Frame 21 O (point h) (δ^21) 46 t :=
    hs.control.frame (by decide) (by decide) hs.seven
  have hh : Match (Tracks fr) 49 (seed reference) h.coeff := by
    apply seeds fr y.root (anchored y.one y.first) hs.sixth
    intro j hj hk
    simpa only [t,top,ite_eq_left (by omega : 4 ≤ j-3),Nat.sub_add_cancel (by omega : 3 ≤ j)]
      using hs.others j hj hk
  have hr : Tracks fr (input rise (scaleWord (-1) (Tangent.axis 1))) 0 :=
    tracked_rise hs.control rfl
  have h7 : x 0 = 0 := by
    change t 0 = 0
    apply seven
    intro i hi
    exact apply_row w.sys (by omega) hh hr (by omega) (by omega) rfl
  have h₇ : Red O (δ^21*7) 0 := h7 ▸ hs.seven
  apply full (x:=t)
  intro i hi
  refine apply_row w.sys hi hh hr ?_ ?_ rfl
  · intro _ j hj
    exact tracked_pair hs.control hj (fun i hi => y.high2_zero (by omega))
      (fun i hi => high_pair y hn hs.pole hi) rfl rfl
  intro _ j hj
  exact tracked_third y h₇ hj

theorem upper (hr : Jet.reading A B D Z 0 + Jet.reading A B D Z 1 ≠ 0) :
    x 0 = 0 ∧ x 1 = 0 ∧ x 3 = 0 ∧ coeffs (tuple x) rise = 0 ∧
      ∀ i, 7 ≤ i → i < 49 → x i = 0 := by
  have ht := top_vanish y hn hs
  have h₂ := ht 2 (by decide)
  have h₃ := ht 3 (by decide)
  change x 1 * Jet.reading A B D Z 0 - coeffs (tuple x) (drift 4) = 0 at h₂
  change x 1 * Jet.reading A B D Z 1 - coeffs (tuple x) (drift 3) = 0 at h₃
  norm_num [coeffs,drift,Point.value,tuple] at h₂ h₃
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  have h₁ : x 1 = 0 := by
    apply (mul_eq_zero.mp (show x 1 * (Jet.reading A B D Z 0 + Jet.reading A B D Z 1) = 0
      by linear_combination h₂+h₃+(x 3)^7*h₇)).resolve_right hr
  rw [h₁,zero_mul,zero_sub,neg_eq_zero] at h₂
  refine ⟨ht 0 (by decide),h₁,eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp h₂).resolve_left (char_ne 4 (by decide))),ht 1 (by decide),?_⟩
  intro i hi hj
  simpa only [top,ite_eq_left (by omega : 4 ≤ i-3),Nat.sub_add_cancel (by omega : 3 ≤ i)]
    using ht (i-3) (by omega)

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
