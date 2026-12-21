module

public import J2.ThreeNinetyOne.Eleven.ThirteenUpper

/-! # The last coordinate is the only possible nonzero normalized entry -/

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

def lower (η : Point K) (γ : Mode) (i : ℕ) :=
  if i = 1 then η.value (left γ) else if i = 2 then η.value (right γ) else 0

theorem lower_late {η : Point K} (γ : Mode) (hi : 3 ≤ i) : lower η γ i = 0 := by
  simp [lower,show i ≠ 1 by omega,show i ≠ 2 by omega]

variable (hs : Scaled O h (point h) a⁻¹ δ x)

include hs

omit [CharP (ResidueField O) 7] in
theorem lower_seeds (hγ : cap γ < 7)
    (hh : Match (Red O) 55 h.coeff (shape (ResidueField O))) (ha : Anchored h (point h))
    (fr : Frame γ O (point h) (δ^cap γ) 47 (lower (five x) γ)) :
    Match (Tracks fr) 49 (seed reference) h.coeff := by
  apply seeds fr hh ha
  · exact hs.control.lower hs.sixth hγ
  intro j hj hk
  rw [lower_late _ (by omega)]
  exact hs.control.lower (hs.others j hj hk) hγ

theorem lower_frame (hγ : cap γ < 7) (hv : Vanish (O:=O) (five x) γ) :
    Frame γ O (point h) (δ^cap γ) 47 (lower (five x) γ) :=
  hs.control.frame (by decide) hv (hs.control.lower hs.seven hγ) rfl rfl

include y hn
variable [CharZero K]

theorem lower_vanish (hi : i = 47 ∨ i = 48) (hphase : phase i = γ) (hγ : cap γ < 7)
    (hv : Vanish (O:=O) (five x) γ) : (five x).value (left γ) = 0 := by
  obtain ⟨f',g',c',e',w⟩ := y.origin
  have fr := lower_frame hs hγ hv
  have hh := lower_seeds hs hγ y.root (anchored y.one y.first) fr
  apply lower_read (x:=lower (five x) γ) hi rfl (fun _ hj _ => lower_late _ hj)
  refine apply_row w.sys (by omega) hphase hh ?_ ?_
  · intro _ j hj
    exact tracked_pair hj (fun i hi => y.high2_zero (by omega))
      (fun i hi => high_pair y hn (hs.control.lower hs.pole hγ) hi) (zero_mul _).symm (zero_mul _).symm
  intro _ j hj
  exact tracked_zero fr (y.high3_zero (by omega)) (high_zero y hn (hs.control.lower hs.seven hγ) hj)

theorem first_four : x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 := by
  have hv := top_vanish y hn hs
  have h₂ : x 2 = 0 := eq_zero_of_pow_eq_zero (n:=7) (hv 1 (by decide))
  have h₃ : x 3 = 0 := eq_zero_of_pow_eq_zero (n:=7) (hv 2 (by decide))
  have h₅ : x 5 = 0 := by
    have he := lower_vanish y hn hs (.inl rfl) (γ:=.square) rfl (by decide) ⟨h₂,h₃⟩
    apply eq_zero_of_pow_eq_zero (n:=2)
    simpa [Point.value,left,five] using he
  have h₄ : x 4 = 0 := by
    have he := lower_vanish y hn hs (.inr rfl) (γ:=.cube) rfl (by decide) ⟨h₂,h₃,h₅⟩
    apply eq_zero_of_pow_eq_zero (n:=3)
    simpa [Point.value,left,five] using he
  exact ⟨h₂,h₃,h₄,h₅⟩

theorem last_ne : x 6 ≠ 0 := by
  intro he
  obtain ⟨i,hi,hne⟩ := hs.active
  apply hne
  have hv := top_vanish y hn hs
  by_cases hj : 7 ≤ i
  · have he' := hv (i-2) (by omega)
    rw [top,ite_eq_left (by omega : 5 ≤ i-2),Nat.sub_add_cancel (by omega : 2 ≤ i)] at he'
    exact he'
  have h₀ : x 0 = 0 := hv 0 (by decide)
  have h₁ : x 1 = 0 := by
    rcases readings_nonzero A B D Z hn with hr|hr
    · exact (mul_eq_zero.mp (show x 1 * reading A B D Z 0 = 0 from hv 3 (by decide))).resolve_right hr
    exact (mul_eq_zero.mp (show x 1 * reading A B D Z 1 = 0 from hv 4 (by decide))).resolve_right hr
  obtain ⟨h₂,h₃,h₄,h₅⟩ := first_four y hn hs
  interval_cases i <;> assumption

end Jet

end Thirteen

end J2.ThreeNinetyOne.Eleven
