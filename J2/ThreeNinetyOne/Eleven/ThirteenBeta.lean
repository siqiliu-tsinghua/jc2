module

public import J2.ThreeNinetyOne.Eleven.ThirteenLower
public import J2.ThreeNinetyOne.Eleven.ThirteenExtraRead

/-! # Vanishing of the singular coefficient of the third response -/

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

variable {δ : K} {x : ℕ → ResidueField O}
    [CharP (ResidueField O) 7] [CharZero K]
    (y : Window O h p q d z a b A B D Z) (hs : Scaled O h (point h) a⁻¹ δ x)
include y hs

omit [CharP (ResidueField O) 7] in
theorem compact_root {r : ℕ → ResidueField O} (fr : Frame .cube O (point h) (δ^6) 3 r) :
    Match (Tracks fr) 49 (Last.compact reference) h.coeff := by
  intro i hi
  have hc : Red O (h.coeff i) (head (reference i)) := by
    rw [show head (reference i) = entry i from heads ⟨i,hi⟩]
    exact y.root i (by omega)
  by_cases hj : i = 6
  · subst i
    exact track fr hc (Packs.zero _ _) (hs.control.lower hs.sixth (by decide : 6 < 7))
  by_cases hk : 8 ≤ i
  · exact track fr hc (Packs.zero _ _) (hs.control.lower (hs.others i hk hi) (by decide : 6 < 7))
  exact fixed fr (anchored y.one y.first i (by omega))

theorem contradiction (hn : (3*A+2*B)*Z ≠ 0) : False := by
  obtain ⟨h₂,h₃,h₄,h₅⟩ := first_four y hn hs
  let r := lower (five x) .cube
  have fr : Frame .cube O (point h) (δ^6) 3 r :=
    hs.control.frame (γ:=.cube) (by decide) ⟨h₂,h₃,h₅⟩
      (hs.control.lower hs.seven (by decide : 6 < 7)) rfl rfl
  obtain ⟨f,g,c,e,w⟩ := y.origin
  have hr : r 1 = 0 := by simp [r,lower,Point.value,left,five,h₄]
  have ht : r 2 = x 6 ^ 3 := by simp [r,lower,Point.value,right,five]
  have hz : r 2 = 0 := Last.zero hs.control.nz hs.control.small rfl hr w (compact_root y hs fr)
  exact last_ne y hn hs (eq_zero_of_pow_eq_zero (ht.symm.trans hz))

end Jet

theorem Window.beta_zero [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]
    (y : Window O h p q d z a b A B D Z) : (3*A+2*B)*Z = 0 := by
  by_contra hn
  obtain ⟨δ,x,hs⟩ := Jet.scale y.root (Jet.point_small y.root) (Red.reciprocal (y.poles hn).1)
  exact Jet.contradiction y hs hn

end Thirteen

end J2.ThreeNinetyOne.Eleven
