module

public import J2.ThreeNinetyOne.Eleven.ShortEchoRows

/-! # Recovery of the inner response at a scale below seven -/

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

namespace Echo

theorem zero2 (K : Type*) [Field K] : low2 (1:K[X]).coeff 1 0 0 = fun _ => 0 := by
  funext i
  simp [low2,peel,force2,move,back,coeff_one]
  split_ifs <;> simp [*]
  repeat' right
  ring

theorem zero3 (K : Type*) [Field K] : low3 (1:K[X]).coeff 1 0 0 = fun _ => 0 := by
  funext i
  simp [low3,peel,force3,move,back,coeff_one]
  split_ifs <;> simp [*]
  repeat' right
  ring

theorem shell2 (h₇ : Red O (d*7) 0) (hi : i < 14) :
    Red O (d*low2 (shell K).coeff 1 0 0 i) 0 := by
  have hr := ((root (RedPoly.one O)).second O.zero_mem O.zero_mem).reduce h₇ hi
  simpa [zero2,back] using hr

theorem shell3 (h₇ : Red O (d*7) 0) (hi : i < 14) :
    Red O (d*low3 (shell K).coeff 1 0 0 i) 0 := by
  have hr := ((root (RedPoly.one O)).third O.zero_mem O.zero_mem).reduce h₇ hi
  simpa [zero3,back] using hr

end Echo

namespace Parallel

theorem scale (hx : Parallel O d (a,b) (c,e)) (hu : Red O u U) :
    Parallel O d (u*a,u*b) (u*c,u*e) :=
  (rules O d).mul (same hu hu) hx

theorem extract (hx : Parallel O d (a,b) (c,e)) (hu : Red O u U)
    (ha : Red O (d*(u*a)) A) (hc : Red O (d*(u*c)) B) (he : Red O (d*e) 0) :
    Red O (d*(u*b)) (A-B) := by
  obtain ⟨_,_,_,_,_,_,hm,hn⟩ := hx.scale hu
  have ht := ((ha.sub hc).sub (hm.sub hn)).add (hu.mul he)
  rw [sub_self,sub_zero,mul_zero,add_zero] at ht
  convert ht using 1
  dsimp
  ring

theorem restore (hx : Parallel O d (a,b) (c,e)) (hu : Red O u U)
    (hc : Red O (d*(u*c)) A) (hb : Red O (d*(u*b)) B) (he : Red O (d*e) 0) :
    Red O (d*(u*a)) (A+B) := by
  refine (hx.scale hu).recover hc ?_
  have ht := hb.sub (hu.mul he)
  rw [mul_zero,sub_zero] at ht
  convert ht using 1
  ring

end Parallel

end Short

end J2.ThreeNinetyOne.Eleven
