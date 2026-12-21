module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenUpper
public import J2.ThreeNinetyOne.Eleven.ThirteenDirections

/-! # Two distinct velocities force both multipliers to have poles -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Septic
namespace Seven

def Off (u v z : K) : Prop :=
  (u = 0 ∧ v ≠ 0 ∧ z = 0) ∨ (u ≠ 0 ∧ v = 2*u ∧ z ≠ 0 ∧ z^2 = u^2*z+u^4)

theorem Off.ne (y : Off u v z) : u ≠ v := by
  rcases y with ⟨rfl,hv,_⟩|⟨hu,rfl,_,_⟩
  · exact Ne.symm hv
  intro he
  exact hu (by linear_combination -he)

theorem Off.active (y : Off u v z) : u ≠ 0 ∨ v ≠ 0 := by
  rcases y with ⟨_,hv,_⟩|⟨hu,_⟩
  · exact .inr hv
  exact .inl hu

theorem original (w : Setup O f g h u v z c e U V Z) (y : U ≠ 0 ∨ V ≠ 0) :
    Window O h u v 1 z (u^2*c) (u^3*e) U V 1 Z := by
  refine ⟨w.root,w.first,w.sys.one,w.ru,w.rv,Red.one _,w.rz,y,.inl one_ne_zero,
    by rw [one_mul]; exact w.nz,?_,f,g,c,e,by simpa only [one_mul] using w⟩
  simpa only [div_one] using linked w.sys w.nz one_ne_zero (one_mul u).symm (one_mul v).symm

section
variable [CharP K 7]

theorem denom (K : Type*) [Field K] [CharP K 7] : (31*32*33:K) ≠ 0 := by
  intro he
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  exact one_ne_zero (α:=K) (by linear_combination 2*he - 9353*h₇)

def jValue (u v z : K) := 3*u^2*v+u*v^2+2*u*z+3*v^3-v*z
def kValue (u v z : K) := 3*u^3+u^2*v+3*u*v^2-2*u*z+v*z

set_option maxHeartbeats 2000000 in
theorem jvalue (u v z : K) :
    small3 (shape K) u v 1 z 0 = jValue u v z := by
  rw [small3,Single.divided,one_pow,sub_self,zero_mul,add_zero,div_eq_iff (denom K),jValue]
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  have h₀ : shape K 0 = 1 := by rw [shape,show entry 0 = 1 from rfl,Int.cast_one]
  have h₁ : shape K 1 = 5 := by rw [shape,show entry 1 = 5 from rfl,Int.cast_ofNat]
  have h₂ : shape K 2 = 3 := by rw [shape,show entry 2 = 3 from rfl,Int.cast_ofNat]
  have h₃ : shape K 3 = 3 := by rw [shape,show entry 3 = 3 from rfl,Int.cast_ofNat]
  norm_num [low3,peel,back,force3,move,h₀,h₁,h₂,h₃]
  linear_combination (42836918688*u^3-32414952096*u^2*v+9212466912*u*v^2-
    315456*u*z-1777859424*v^3+3371808*v*z)*h₇

set_option maxHeartbeats 2000000 in
theorem kvalue (u v z : K) :
    small3 (shape K) u v 1 z 2 = kValue u v z := by
  rw [small3,Single.divided,one_pow,sub_self,zero_mul,add_zero,div_eq_iff (denom K),kValue]
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  have h₀ : shape K 0 = 1 := by rw [shape,show entry 0 = 1 from rfl,Int.cast_one]
  have h₁ : shape K 1 = 5 := by rw [shape,show entry 1 = 5 from rfl,Int.cast_ofNat]
  have h₂ : shape K 2 = 3 := by rw [shape,show entry 2 = 3 from rfl,Int.cast_ofNat]
  have h₃ : shape K 3 = 3 := by rw [shape,show entry 3 = 3 from rfl,Int.cast_ofNat]
  have h₄ : shape K 4 = 5 := by rw [shape,show entry 4 = 5 from rfl,Int.cast_ofNat]
  have h₅ : shape K 5 = 1 := by rw [shape,show entry 5 = 1 from rfl,Int.cast_one]
  norm_num [low3,peel,back,force3,move,h₀,h₁,h₂,h₃,h₄,h₅]
  linear_combination (11241700416*u^3-4772263008*u^2*v+7272989856*u*v^2-
    541632*u*z-1131356160*v^3+6056160*v*z)*h₇

theorem Off.first (y : Off u v z) : jValue u v z ≠ 0 := by
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  unfold jValue
  rcases y with ⟨rfl,hv,rfl⟩|⟨hu,rfl,_,_⟩
  · simpa using mul_ne_zero (char_ne (K:=K) 3 (by decide)) (pow_ne_zero 3 hv)
  intro he
  exact pow_ne_zero 3 hu (by linear_combination 5*u^3*h₇-he)

theorem Off.pair (y : Off u v z) :
    Jet.reading u v 1 z 0 + Jet.reading u v 1 z 1 ≠ 0 := by
  intro he
  simp only [Jet.reading,small2,one_mul,Nat.add_zero,show 2+1 = 3 from rfl,← add_div,
    (start2 u v z).1,(start2 u v z).2] at he
  have ht := (div_eq_zero_iff.mp he).resolve_right (factor_ne K)
  rcases y with ⟨rfl,hv,rfl⟩|⟨hu,rfl,_,hz⟩
  · exact mul_ne_zero (char_ne 2 (by decide)) (pow_ne_zero 2 hv) (by linear_combination ht)
  have h₇ : (7:K) = 0 := CharP.cast_eq_zero _ 7
  exact pow_ne_zero 4 hu (by linear_combination hz+(20*u^2-z)*ht-54*u^4*h₇)

end

theorem poles [CharP (ResidueField O) 7]
    (y : Window O h u v 1 z a b U V 1 Z) (ho : Off U V Z) : a ∉ O ∧ b ∉ O := by
  refine ⟨fun ha => ho.ne (y.integral ha).2.1,?_⟩
  intro hb
  obtain ⟨C,hc⟩ := Red.exists_of_mem hb
  have he := (y.read3 (by decide : 0 < 15)).eq (hc.mul (y.high3_zero (by decide)))
    (sub_eq_zero.mp (y.link.three 0 (by decide)))
  rw [jvalue,mul_zero] at he
  exact ho.first he

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
