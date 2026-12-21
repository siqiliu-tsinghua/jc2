module

public import J2.ThreeNinetyOne.Eleven.ThirteenTable

/-! # Two independent entries of the second response -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent

namespace Jet

set_option maxHeartbeats 3200000 in
theorem low_pattern [CharP K 7] (u v z : K) (hi : i < 10) :
    low2 (shape K) u v z (2+i) = (firstWeight i:K)*low2 (shape K) u v z 2 +
      (nextWeight i:K)*low2 (shape K) u v z 3 := by
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  have h0 : shape K 0 = 1 := by rw [shape,show entry 0 = 1 from rfl,Int.cast_one]
  have h1 : shape K 1 = 5 := by rw [shape,show entry 1 = 5 from rfl,Int.cast_ofNat]
  have h2 : shape K 2 = 3 := by rw [shape,show entry 2 = 3 from rfl,Int.cast_ofNat]
  have h3 : shape K 3 = 3 := by rw [shape,show entry 3 = 3 from rfl,Int.cast_ofNat]
  have h4 : shape K 4 = 5 := by rw [shape,show entry 4 = 5 from rfl,Int.cast_ofNat]
  have h5 : shape K 5 = 1 := by rw [shape,show entry 5 = 1 from rfl,Int.cast_one]
  have h6 : shape K 6 = 0 := by rw [shape,show entry 6 = 0 from rfl,Int.cast_zero]
  have h7 : shape K 7 = 5 := by rw [shape,show entry 7 = 5 from rfl,Int.cast_ofNat]
  have h8 : shape K 8 = 4 := by rw [shape,show entry 8 = 4 from rfl,Int.cast_ofNat]
  have h9 : shape K 9 = 1 := by rw [shape,show entry 9 = 1 from rfl,Int.cast_one]
  have h10 : shape K 10 = 1 := by rw [shape,show entry 10 = 1 from rfl,Int.cast_one]
  have h11 : shape K 11 = 4 := by rw [shape,show entry 11 = 4 from rfl,Int.cast_ofNat]
  rw [(start2 u v z).1,(start2 u v z).2]
  interval_cases i <;>
    norm_num [-mul_eq_zero,firstWeight,nextWeight,low2,peel,back,force2,move,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  · linear_combination (-867935*u^2+570011*u*v-353509*v^2-2009*z)*h₇
  · linear_combination (-257410*u^2+529755*u*v-1156937*v^2-8034*z)*h₇
  · linear_combination (-41205*u^2+563244*u*v-404928*v^2-3615*z)*h₇
  · linear_combination (-343840*u^2+737459*u*v-192825*v^2-2412*z)*h₇
  · linear_combination (-21686*u^2+55815*u*v-96413*v^2-2010*z)*h₇
  · linear_combination (-776720*u^2)*h₇
  · linear_combination (-723928*u^2-1408960*u*v)*h₇
  · linear_combination (89341*u^2-2110905*u*v-192825*v^2+4015*z)*h₇
  · linear_combination (-426850*u^2-825081*u*v-385645*v^2+4822*z)*h₇
  · linear_combination (-3007589*u^2-1173854*u*v-179970*v^2+1605*z)*h₇

def reading (u v d z : K) (i : ℕ) := small2 (shape K) u v d z i

theorem reading_eq [CharP K 7] (u v d z : K) (hi : i < 10) :
    reading u v d z i = (firstWeight i:K)*reading u v d z 0 +
      (nextWeight i:K)*reading u v d z 1 := by
  unfold reading small2
  rw [low_pattern _ _ _ hi,add_div,mul_div_assoc,mul_div_assoc]

theorem readings_nonzero [CharP K 7] (u v d z : K) (hn : (3*u+2*v)*z ≠ 0) :
    reading u v d z 0 ≠ 0 ∨ reading u v d z 1 ≠ 0 := by
  by_contra! he
  have h₀ : low2 (shape K) (d*u) (d*v) z 2 = 0 :=
    (div_eq_zero_iff.mp he.1).resolve_right (factor_ne _)
  have h₁ : low2 (shape K) (d*u) (d*v) z 3 = 0 :=
    (div_eq_zero_iff.mp he.2).resolve_right (factor_ne _)
  rw [(start2 _ _ _).1] at h₀
  rw [(start2 _ _ _).2] at h₁
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  have hf : d*u = d*v := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n:=2)
    linear_combination 3*h₀+h₁-(2*(d*u)*(d*v)+(d*v)^2+z)*h₇
  rw [hf] at h₀
  have hz : z = 0 := by
    have ht : 3*z = 0 := by linear_combination h₀-(d*v)^2*h₇
    exact (mul_eq_zero.mp ht).resolve_left (char_ne 3 (by decide))
  exact hn (by rw [hz,mul_zero])

end Jet

end Thirteen

end J2.ThreeNinetyOne.Eleven
