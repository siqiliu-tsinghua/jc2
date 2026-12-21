module

public import J2.ThreeNinetyOne.Eleven.SepticGapTrack
public import J2.ThreeNinetyOne.Eleven.SepticGapValues

/-! # Recovering the response ratio when the gap is a unit -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Gap

section
variable [CharP K 7] {y : ℕ → K}

theorem isolate (hz : z ≠ 0) (hn : ∃ i < 6, y i ≠ 0)
    (hm : u^2*z*(2*y 2)-z^2*(y 0+5*y 5) = 0)
    (hc : ∀ i < 9, ∀ j < 9, upper y j*lower y u z i-lower y u z j*upper y i = 0) :
    lower y u z 0 ≠ 0 ∧ ∀ i < 9, lower y u z i =
      (Test.weightAt true i:K)*lower y u z 0 := by
  have n₂ : (2:K) ≠ 0 := char_ne 2 (by decide)
  have n₃ : (3:K) ≠ 0 := char_ne 3 (by decide)
  have n₄ : (4:K) ≠ 0 := char_ne 4 (by decide)
  have n₅ : (5:K) ≠ 0 := char_ne 5 (by decide)
  have n₆ : (6:K) ≠ 0 := char_ne 6 (by decide)
  have h₁ : y 1 = 0 := by
    have he := hc 1 (by decide) 3 (by decide)
    simp only [upper,lower,mul_zero,sub_zero] at he
    by_contra h
    exact mul_ne_zero (mul_ne_zero n₂ h) (mul_ne_zero (mul_ne_zero n₆ hz) h) he
  have h₂ : y 2 = 0 := by
    have he := hc 2 (by decide) 4 (by decide)
    simp only [upper,lower,zero_mul,sub_zero] at he
    by_contra h
    exact mul_ne_zero (mul_ne_zero n₃ h) (mul_ne_zero (mul_ne_zero n₂ hz) h) he
  have h₃ : y 3 = 0 := by
    have he := hc 3 (by decide) 5 (by decide)
    simp only [upper,lower,h₁,mul_zero,sub_zero] at he
    by_contra h
    exact mul_ne_zero (mul_ne_zero n₄ h) (mul_ne_zero (mul_ne_zero n₅ hz) h) he
  have he : y 0 + 5*y 5 = 0 := by
    rw [h₂,mul_zero,mul_zero,zero_sub,neg_eq_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 hz)
  have h₄ : y 0+y 4 = 0 := by
    by_contra h
    have hx := mul_ne_zero n₃ h
    have ha := hc 0 (by decide) 2 (by decide)
    have hb := hc 7 (by decide) 2 (by decide)
    simp only [upper,lower,h₂,mul_zero,add_zero,sub_zero] at ha hb
    have hd := (mul_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hx)).resolve_left
      (mul_ne_zero n₃ hz)
    have hf := (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hx)).resolve_left hz
    have hg : y 5 = 0 := (mul_eq_zero.mp (show 4*y 5 = 0 by
      linear_combination he-hd)).resolve_left n₄
    have hh : 3*(y 0+y 4) = 0 := by linear_combination hf+3*hd-7*hg
    exact hx hh
  have ha : y 0+y 5 ≠ 0 := by
    intro hd
    have hg : y 5 = 0 := (mul_eq_zero.mp (show 4*y 5 = 0 by
      linear_combination he-hd)).resolve_left n₄
    rw [hg,add_zero] at hd
    rw [hd,zero_add] at h₄
    obtain ⟨i,hi,h⟩ := hn
    apply h
    interval_cases i <;> assumption
  constructor
  · simpa only [lower,h₂,mul_zero,add_zero] using mul_ne_zero (mul_ne_zero n₃ hz) ha
  intro i hi
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  have h₆ : (6:K) = -1 := by linear_combination h₇
  interval_cases i <;> norm_num [lower,h₁,h₂,h₃,h₄,Test.weightAt,lead]
  rw [h₆]
  linear_combination 3*z*h₄ + z*y 5*h₇

end

variable [CharP (ResidueField O) 7] [CharZero K] [IsAlgClosed K]

theorem recover (x : Lifted O f g h u v z F G H U V Z)
    (h₇ : h.coeff 7 = (lead true:K))
    (hh : Match (Red O) 49 h.coeff (model (ResidueField O) true))
    (h₂ : Pattern O true 10 (high2 h.coeff)) (hb : Red O (v/u) 0) (hz : Z ≠ 0) :
    Pattern O true 9 (high3 h.coeff) := by
  obtain ⟨d,y,hn,hr⟩ := observe x h₇ hh h₂ hb
  have hy : Reads O h (v/u) d y := hr
  have hl {i : ℕ} (hi : i < 9) := hy.lower x.ru x.rz hi
  have hc (i : ℕ) (hi : i < 9) (j : ℕ) (hj : j < 9) :
      upper y j*lower y U Z i-lower y U Z j*upper y i = 0 := by
    apply (((hy.upper hj).mul (hl hi)).sub ((hl hj).mul (hy.upper hi))).of_eq_zero
    linear_combination d^2 * third_scale x hi hj
  obtain ⟨ha,he⟩ := isolate hz hn (hy.mean x) hc
  refine pattern_of_ratio (T:=fun i => d*Single.divided h.coeff 1 (v/u) z u (3+i)) ?_ ha ?_
  · intro i hi
    rw [← he i hi]
    exact hl hi
  intro i hi
  linear_combination d * third_scale x hi (by decide : 0 < 9)

theorem zero (x : Lifted O f g h u v z F G H U V Z)
    (hf : F = Good.linear 1^21) : V = 0 ∧ Z = 0 := by
  have hv := Tall.velocity x hf
  refine ⟨hv,?_⟩
  by_contra hz
  obtain ⟨f',g',h',v',z',F',G',H',y,h₇,hh⟩ := normalize (tall:=true) x hf
  have h₂ := pattern₂ y hh (by simpa [hv] using hz)
  apply Tall.impossible y h₇ hh h₂
  exact (divide y hh hv hz).elim id fun hb => recover y h₇ hh h₂ hb hz

end Gap

end Septic

end J2.ThreeNinetyOne.Eleven
