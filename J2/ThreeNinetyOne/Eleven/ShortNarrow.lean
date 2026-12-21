module

public import J2.ThreeNinetyOne.Eleven.ShortRepeat

/-! # Only the fifth outer entry can survive the comparison -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)}

variable {y : ℕ → ResidueField O} {T : ResidueField O}

open Edge

namespace Common

structure Narrow (x y : ℕ → K) : Prop where
  first : ∀ i < 7, i ≠ 5 → x i = 0
  second : ∀ i < 7, i ≠ 0 → y i = 0
  cross : x 5*y 0 = 0

theorem narrow_rows [CharP K 7] {x y : ℕ → K} (h₀ : x 0 = 0)
    (hp : ∀ i < 7, ∀ j < 7, x i*y j = x j*y i)
    (hr : ∀ i < 7, i ≠ 3 → diff x y i = 0) : Narrow x y := by
  have h₁ : ∀ i < 7, i ≠ 3 → x (a₂ i).1 = 0 → y (y₂ i).1 = 0 := by
    intro i hi hj h
    apply (mul_eq_zero.mp (show value y y₂ i = 0 by
      rw [sub_eq_zero.mp (hr _ hi hj),value,h,mul_zero])).resolve_left
    apply char_ne
    interval_cases i <;> decide
  have h₂ : ∀ i < 7, i ≠ 3 → i ≠ 5 → y (y₂ i).1 = 0 → x (a₂ i).1 = 0 := by
    intro i hi hj hk h
    apply (mul_eq_zero.mp (show value x a₂ i = 0 by
      rw [← sub_eq_zero.mp (hr _ hi hj),value,h,mul_zero])).resolve_left
    apply char_ne
    interval_cases i <;> first | contradiction | decide
  have h₃ : x 5*y 0 = 0 := by rw [hp 5 (by decide) 0 (by decide),h₀,zero_mul]
  have ht : ∀ i < 7, i ≠ 5 → x i = 0 := by
    by_cases hy : ∀ j < 7, y j = 0
    · have he (i) (hi : i < 7) (hj : i ≠ 3) (hk : i ≠ 5) :=
        h₂ i hi hj hk (hy _ (by interval_cases i <;> decide))
      intro i hi hn
      interval_cases i
      · exact h₀
      · exact he 6 (by decide) (by decide) (by decide)
      · exact he 0 (by decide) (by decide) (by decide)
      · exact he 1 (by decide) (by decide) (by decide)
      · exact he 2 (by decide) (by decide) (by decide)
      · contradiction
      exact he 4 (by decide) (by decide) (by decide)
    push Not at hy
    obtain ⟨j,hj,hy⟩ := hy
    have he (i) (hi : i < 7) (h : y i = 0) : x i = 0 := by
      apply (mul_eq_zero.mp _).resolve_right hy
      rw [hp i hi j hj,h,mul_zero]
    have e₂ : x 2 = 0 := he 2 (by decide) (h₁ 5 (by decide) (by decide) h₀)
    have e₄ : x 4 = 0 := he 4 (by decide) (h₁ 0 (by decide) (by decide) e₂)
    have e₆ : x 6 = 0 := he 6 (by decide) (h₁ 2 (by decide) (by decide) e₄)
    have e₁ : x 1 = 0 := he 1 (by decide) (h₁ 4 (by decide) (by decide) e₆)
    have e₃ : x 3 = 0 := he 3 (by decide) (h₁ 6 (by decide) (by decide) e₁)
    intro i hi hn
    interval_cases i <;> first | assumption | contradiction
  refine ⟨ht,?_,h₃⟩
  have hs (i) (hi : i < 7) (hj : i ≠ 3) := h₁ i hi hj
    (ht _ (by interval_cases i <;> decide) (by interval_cases i <;> first | contradiction | decide))
  intro i hi hn
  interval_cases i
  · contradiction
  · exact hs 4 (by decide) (by decide)
  · exact hs 5 (by decide) (by decide)
  · exact hs 6 (by decide) (by decide)
  · exact hs 0 (by decide) (by decide)
  · exact hs 1 (by decide) (by decide)
  exact hs 2 (by decide) (by decide)

theorem narrow [CharZero K] [CharP (ResidueField O) 7]
    (s : Common O r c ε d x y T) (st : Stage O f g h r t l w v z c e δ P Q H D)
    (sc : Zoom O δ v z ε B V Z) : Narrow x y := by
  apply narrow_rows (s.zero st.frame sc) (fun _ hi _ hj => s.slope hi hj)
  intro i hi hj
  by_cases hk : i < 3
  · exact s.repeat_eq st sc hk
  exact s.middle st sc (by omega) hi

theorem Narrow.empty [CharP K 7] {x y : ℕ → K} (hh : Narrow x y)
    (he : diff x y 3 = 0) : (∀ i < 7, x i = 0) ∧ (∀ i < 7, y i = 0) := by
  have hx : x 5 = 0 ∧ y 0 = 0 := by
    have ht : ((5:ℕ):K)*y 0 = ((3:ℕ):K)*x 5 := sub_eq_zero.mp he
    rcases mul_eq_zero.mp hh.cross with h|h
    · rw [h,mul_zero] at ht
      exact ⟨h,(mul_eq_zero.mp ht).resolve_left (char_ne 5 (by decide))⟩
    rw [h,mul_zero] at ht
    exact ⟨(mul_eq_zero.mp ht.symm).resolve_left (char_ne 3 (by decide)),h⟩
  constructor
  · intro i hi
    by_cases hk : i = 5
    · exact hk.symm ▸ hx.1
    exact hh.first _ hi hk
  intro i hi
  by_cases hk : i = 0
  · exact hk.symm ▸ hx.2
  exact hh.second _ hi hk

end Common

end Short

end J2.ThreeNinetyOne.Eleven
