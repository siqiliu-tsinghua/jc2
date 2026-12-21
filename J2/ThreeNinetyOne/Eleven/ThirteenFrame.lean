module

public import J2.ThreeNinetyOne.Eleven.ThirteenControl

/-! # Valuation bounds for all retained and omitted monomials -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.Packed
namespace Jet

variable {δ : K} {ξ : Point K} {η : Point (ResidueField O)}
    {γ : Mode} {x : ℕ → ResidueField O}

namespace Control

variable (y : Control O ξ δ η)

theorem extremal (γ : Mode) :
    left γ ≠ 0 ∧ right γ ≠ 0 ∧ weight (left γ) = cap γ ∧ weight (right γ) = cap γ := by
  cases γ <;> decide

include y

theorem frame [CharP (ResidueField O) 7] (hn : 2 < n)
    (hv : Vanish (O:=O) η γ) (h7 : Red O (δ^cap γ*7) (x 0))
    (hl : x 1 = η.value (left γ)) (hr : x 2 = η.value (right γ)) :
    Frame γ O ξ (δ^cap γ) n x := by
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  refine ⟨?_,?_,?_,y.small_all⟩
  · rw [show (49:K) = 7*7 by norm_num,← mul_assoc]
    simpa only [Nat.cast_ofNat,h₇,mul_zero] using h7.mul (Red.ofNat O 7)
  · intro m hm
    rw [member,not_le] at hm
    have hcap : cap γ ≤ 7 := by cases γ <;> decide
    exact y.lower (y.monomial m) (hcap.trans_lt hm)
  intro m _
  obtain ⟨hnl,hnr,hal,har⟩ := extremal γ
  by_cases h0 : m = 0
  · subst m
    have hf : factor γ 0 = 7 := by cases γ <;> decide
    rw [coord,ite_eq_left rfl,hf]
    exact ⟨_,Packs.axis x (by omega),by simpa [Point.value] using h7⟩
  rw [coord,ite_eq_right h0]
  by_cases hm : m = left γ
  · subst m
    have hf : factor γ (left γ) = 1 := by simp [factor]
    rw [ite_eq_left rfl,hf,Nat.cast_one,one_mul]
    refine ⟨_,Packs.axis x (by omega),?_⟩
    rw [hl,← hal]
    exact y.monomial _
  rw [ite_eq_right hm]
  by_cases hr' : m = right γ
  · subst m
    have hf : factor γ (right γ) = 1 := by simp [factor]
    rw [ite_eq_left rfl,hf,Nat.cast_one,one_mul]
    refine ⟨_,Packs.axis x (by omega),?_⟩
    rw [hr,← har]
    exact y.monomial _
  rw [ite_eq_right hr']
  refine ⟨_,Packs.zero _ _,?_⟩
  unfold factor
  split
  next hh =>
    rw [Nat.cast_one,one_mul]
    rcases hh with hj|⟨hj,hk⟩|hk|hk
    · exact y.lower (y.monomial m) hj
    · rw [← hj,← early_zero hv m hk]
      exact y.monomial _
    · exact (hm hk).elim
    exact (hr' hk).elim
  next =>
    rw [Nat.cast_ofNat,← mul_assoc]
    simpa only [mul_zero] using h7.mul (y.tiny m h0)

end Control
end Jet

end Thirteen

end J2.ThreeNinetyOne.Eleven
