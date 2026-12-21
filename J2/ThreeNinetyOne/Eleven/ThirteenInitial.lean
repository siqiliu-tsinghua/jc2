module

public import J2.ThreeNinetyOne.Eleven.ThirteenHigh

/-! # Initial coefficients of the two responses -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Septic

section
variable [CharP K 7]

theorem start2 (u v z : K) :
    low2 (shape K) u v z 2 = u^2+3*u*v+3*v^2+3*z ∧
    low2 (shape K) u v z 3 = -2*u^2+3*u*v-v^2-2*z := by
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  have h₀ : shape K 0 = 1 := by rw [shape,show entry 0 = 1 from rfl,Int.cast_one]
  have h₁ : shape K 1 = 5 := by rw [shape,show entry 1 = 5 from rfl,Int.cast_ofNat]
  have h₂ : shape K 2 = 3 := by rw [shape,show entry 2 = 3 from rfl,Int.cast_ofNat]
  have h₃ : shape K 3 = 3 := by rw [shape,show entry 3 = 3 from rfl,Int.cast_ofNat]
  norm_num [low2,peel,back,force2,move,h₀,h₁,h₂,h₃]
  constructor
  · linear_combination (-867935*u^2+570011*u*v-353509*v^2-2009*z)*h₇
  · linear_combination (-257410*u^2+529755*u*v-1156937*v^2-8034*z)*h₇

set_option maxHeartbeats 2000000 in
theorem start3 (u v z : K) :
    low3 (shape K) u v z 4 = -(3*u+2*v)*z := by
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  have h₀ : shape K 0 = 1 := by rw [shape,show entry 0 = 1 from rfl,Int.cast_one]
  have h₁ : shape K 1 = 5 := by rw [shape,show entry 1 = 5 from rfl,Int.cast_ofNat]
  have h₂ : shape K 2 = 3 := by rw [shape,show entry 2 = 3 from rfl,Int.cast_ofNat]
  have h₃ : shape K 3 = 3 := by rw [shape,show entry 3 = 3 from rfl,Int.cast_ofNat]
  have h₄ : shape K 4 = 5 := by rw [shape,show entry 4 = 5 from rfl,Int.cast_ofNat]
  norm_num [low3,peel,back,force3,move,h₀,h₁,h₂,h₃,h₄]
  linear_combination (20106999360*u^3-11171820672*u^2*v+7693221888*u*v^2-
    367323*u*z-4525424640*v^3+13468526*v*z)*h₇

theorem first3 (p q d z : K) :
    small3 (shape K) p q d z 1 / 2 = -(3*p+2*q)*z := by
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  rw [small3,Single.divided,show 3+1 = 4 from rfl,start3,start3,mul_zero,mul_zero,
    add_zero,div_div,show (31*32*33*2:K) = 1 by linear_combination 9353*h₇,div_one]

end

variable [CharP (ResidueField O) 7] (y : Window O h p q d z a b A B D Z)


include y

theorem Window.beta : Red O (7*b) (-(3*A+2*B)*Z) := by
  rw [← first3 A B D Z]
  exact y.bound3

theorem Window.integral (ha : a ∈ O) : D ≠ 0 ∧ A = B ∧ Z = 0 := by
  obtain ⟨C,hc⟩ := Red.exists_of_mem ha
  have hr (i : ℕ) (hi : i < 10) : low2 (shape (ResidueField O)) (D*A) (D*B) Z (2+i) = 0 := by
    have hj : i < 16 := by omega
    have he := (y.read2 hj).eq (hc.mul (y.high2_zero hj)) (sub_eq_zero.mp (y.link.two i hi))
    rw [mul_zero,small2] at he
    exact (div_eq_zero_iff.mp he).resolve_right (factor_ne _)
  have h₀ := hr 0 (by decide)
  have h₁ := hr 1 (by decide)
  rw [Nat.add_zero,(start2 _ _ _).1] at h₀
  rw [show 2+1 = 3 from rfl,(start2 _ _ _).2] at h₁
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  have he : D*A = D*B := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n:=2)
    linear_combination 3*h₀+h₁-(2*(D*A)*(D*B)+(D*B)^2+Z)*h₇
  rw [he] at h₀
  have hz : Z = 0 := by
    have ht : 3*Z = 0 := by linear_combination h₀-(D*B)^2*h₇
    exact (mul_eq_zero.mp ht).resolve_left (char_ne 3 (by decide))
  have hd := y.live.resolve_right (not_ne_iff.mpr hz)
  exact ⟨hd,mul_left_cancel₀ hd he,hz⟩

theorem Window.poles (hn : (3*A+2*B)*Z ≠ 0) :
    a ∉ O ∧ b ∉ O := by
  constructor
  · intro ha
    exact hn (by rw [(y.integral ha).2.2,mul_zero])
  intro hb
  obtain ⟨C,hc⟩ := Red.exists_of_mem hb
  have he := y.beta.eq ((Red.ofNat O 7).mul hc) rfl
  have h₇ : (7:ResidueField O) = 0 := CharP.cast_eq_zero _ 7
  rw [h₇,zero_mul,neg_mul,neg_eq_zero] at he
  exact hn he

end Thirteen

end J2.ThreeNinetyOne.Eleven
