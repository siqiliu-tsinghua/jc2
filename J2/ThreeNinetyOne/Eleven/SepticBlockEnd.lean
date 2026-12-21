module

public import J2.ThreeNinetyOne.Eleven.SepticBlockProject

/-! # Triangular elimination of the surviving six coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

namespace Block

variable [CharP K 7] {x y : ℕ → K}

omit [CharP K 7] in
theorem zero_six (hn : ∃ i < 6, y i ≠ 0)
    (h₀ : y 0 = 0) (h₁ : y 1 = 0) (h₂ : y 2 = 0)
    (h₃ : y 3 = 0) (h₄ : y 4 = 0) (h₅ : y 5 = 0) : False := by
  obtain ⟨i,hi,h⟩ := hn
  interval_cases i <;> contradiction

open Check.LinearMod

set_option maxHeartbeats 3000000 in
theorem noIntegral (hn : ∃ i < 6, y i ≠ 0)
    (hm : ∀ i < 104, image x i = short y i) (hf : x 5 = short y 104)
    (ha : Integral x a) : False := by
  have ht := reduced hm hf ha
  have e₀ := ht 0 (by decide)
  have e₂ := ht 2 (by decide)
  have e₉ := ht 9 (by decide)
  have e₁₀ := ht 10 (by decide)
  have e₁₂ := ht 12 (by decide)
  have e₁₃ := ht 13 (by decide)
  norm_num [short,action,Finset.sum_range_succ,packed,values,fifth,link]
    at e₀ e₂ e₉ e₁₀ e₁₂ e₁₃
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  have h₅ : y 5 = 0 := by linear_combination 2*e₁₂ - 11*y 5*h₇
  rw [h₅] at e₂ e₉
  have h₁ : y 1 = 0 := by linear_combination y 1*h₇ - e₂
  rw [h₁] at e₉
  have h₃ : y 3 = 0 := by linear_combination 5*e₉ - 2*y 3*h₇
  rw [h₃] at e₁₃
  have h₂ : y 2 = 0 := by linear_combination 5*e₁₃ - 27*y 2*h₇
  rw [h₂] at e₁₀
  have h₄ : y 4 = 0 := by linear_combination 5*e₁₀ - 12*y 4*h₇
  rw [h₄] at e₀
  have h₀ : y 0 = 0 := by linear_combination 4*e₀ - y 0*h₇
  exact zero_six hn h₀ h₁ h₂ h₃ h₄ h₅

set_option maxHeartbeats 3000000 in
theorem noPolar (hn : ∃ i < 6, y i ≠ 0)
    (hm : ∀ i < 104, image x i = short y i) (hf : x 5 = short y 104)
    (ha : Polar x) : False := by
  have ht := reducedPole hm hf ha
  have e₀ := ht 0 (by decide)
  have e₂ := ht 2 (by decide)
  have e₃ := ht 3 (by decide)
  have e₄ := ht 4 (by decide)
  have e₆ := ht 6 (by decide)
  have e₁₂ := ht 12 (by decide)
  norm_num [short,action,Finset.sum_range_succ,packed,values,shift,extra,link]
    at e₀ e₂ e₃ e₄ e₆ e₁₂
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  refine zero_six hn (e₄.resolve_left ?_) (e₁₂.resolve_left ?_)
    (e₃.resolve_left ?_) (e₆.resolve_left ?_) (e₀.resolve_left ?_) e₂
  · intro h; exact one_ne_zero (α:=K) (by linear_combination 3*h - 2*h₇)
  · intro h; exact one_ne_zero (α:=K) (by linear_combination 3*h₇ - 2*h)
  · intro h; exact one_ne_zero (α:=K) (by linear_combination 3*h - 2*h₇)
  · intro h; exact one_ne_zero (α:=K) (by linear_combination 4*h - h₇)
  intro h; exact one_ne_zero (α:=K) (by linear_combination h₇ - h)

end Block

theorem Deep.impossible [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 7]
    {Y : ResidueField O} (y : Deep O h p q v z c e Y) : False := by
  obtain ⟨x,hn,hc,ha⟩ := Block.cases y
  obtain ⟨w,hw,hm,hf⟩ := Block.project hc hn
  rcases ha with ⟨A,ha⟩|ha
  · exact Block.noIntegral hw hm hf ha
  exact Block.noPolar hw hm hf ha

end Septic

end J2.ThreeNinetyOne.Eleven
