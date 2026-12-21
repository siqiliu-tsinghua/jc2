module

public import J2.ThreeNinetyOne.Eleven.TangentTable
public import J2.ThreeNinetyOne.Eleven.TangentRules

/-! # The first three equations at the residual point -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Good IsLocalRing

namespace Tangent

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

def sample (small : Bool) (i : ℕ) : ℤ := (seed small i).c

def model (K : Type*) [Field K] (small : Bool) (i : ℕ) : K := sample small i

set_option maxHeartbeats 1200000 in
theorem readings (small : Bool) :
    high2 (sample small) 0 % 7 = 1 ∧ high2 (sample small) 1 % 7 = 5 ∧
    high2 (sample small) 2 % 7 = 3 ∧ high3 (sample small) 0 % 7 = 0 ∧
    low3 (sample small) 1 1 2 3 % 7 = 2 := by
  cases small <;> decide +kernel

theorem cast_rules (K : Type*) [Field K] : Rules (fun i : ℤ => fun a : K => (i:K) = a) := by
  constructor
  · intro i; simp
  · intro i j a b h k; rw [Int.cast_add,h,k]
  · intro i j a b h k; rw [Int.cast_sub,h,k]
  · intro i j a b h k; rw [Int.cast_mul,h,k]

theorem cast_match (K : Type*) [Field K] (small : Bool) :
    Match (fun i : ℤ => fun a : K => (i:K) = a) 49 (sample small) (model K small) :=
  fun _ _ => rfl

theorem terms (K : Type*) [Field K] [CharP K 7] (small : Bool) :
    high2 (model K small) 0 = 1 ∧ high2 (model K small) 1 = 5 ∧
    high2 (model K small) 2 = 3 ∧ high3 (model K small) 0 = 0 ∧
    low3 (model K small) 1 1 2 3 = 2 := by
  obtain ⟨a,b,c,d,e⟩ := readings small
  have T := cast_rules K
  have hr := cast_match K small
  have h₂ := T.far2 hr
  have h₃ := T.far3 hr
  have h₄ := T.third (by decide) hr (Int.cast_one (R:=K)) (Int.cast_one (R:=K))
    (Int.cast_ofNat (R:=K) 2)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← h₂ 0 (by decide),CharP.intCast_eq_intCast_mod K 7,Nat.cast_ofNat,a,Int.cast_one]
  · rw [← h₂ 1 (by decide),CharP.intCast_eq_intCast_mod K 7,Nat.cast_ofNat,b,Int.cast_ofNat]
  · rw [← h₂ 2 (by decide),CharP.intCast_eq_intCast_mod K 7,Nat.cast_ofNat,c,Int.cast_ofNat]
  · rw [← h₃ 0 (by decide),CharP.intCast_eq_intCast_mod K 7,Nat.cast_ofNat,d,Int.cast_zero]
  rw [← h₄ 3 (by decide),CharP.intCast_eq_intCast_mod K 7,Nat.cast_ofNat,e,Int.cast_ofNat]

theorem model_low (K : Type*) [Field K] (small : Bool) :
    model K small 0 = 1 ∧ model K small 1 = 6 ∧ model K small 2 = 1 ∧
    model K small 3 = 6 ∧ model K small 4 = 1 := by
  have hr (i : ℕ) (v : ℤ) (he : sample small i = v) : model K small i = v := by
    rw [model,he]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa using hr 0 1 (by cases small <;> rfl)
  · simpa using hr 1 6 (by cases small <;> rfl)
  · simpa using hr 2 1 (by cases small <;> rfl)
  · simpa using hr 3 6 (by cases small <;> rfl)
  simpa using hr 4 1 (by cases small <;> rfl)

variable [CharP K 7]

theorem low_terms (small : Bool) (u v z : K) :
    low2 (model K small) u v z 2 = 37*38*(4*u^2+2*u*v+4*v^2+4*z) ∧
    low2 (model K small) u v z 3 = 37*38*(u^2+6*u*v+4*v^2+z) ∧
    low2 (model K small) u v z 4 = 37*38*(6*u^2+4*u*v+z) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := model_low K small
  have hp : (7:K) = 0 := CharP.cast_eq_zero K 7
  norm_num [low2,peel,force2,move,back,h₀,h₁,h₂,h₃,h₄]
  refine ⟨?_,?_,?_⟩
  · linear_combination (-1530056*u^2+683612*u*v-354312*v^2-2812*z)*hp
  · linear_combination (317710*u^2+175380*u*v-1389128*v^2-9842*z)*hp
  linear_combination (-820492*u^2+1125688*u*v-134976*v^2-1406*z)*hp

theorem factor_ne (K : Type*) [Field K] [CharP K 7] : (37*38:K) ≠ 0 := by
  intro h
  have hp : (7:K) = 0 := CharP.cast_eq_zero K 7
  apply one_ne_zero (α:=K)
  linear_combination 201*hp-h

theorem direction (small : Bool)
    (hr : ∀ i < 3, low2 (model K small) u v z (2+i) = c*(37*38)*high2 (model K small) i) :
    u = v ∧ z = 2*u^2 ∧ c = 4*u^2 := by
  obtain ⟨ha,hb,hc,-⟩ := terms K small
  obtain ⟨h₁,h₂,h₃⟩ := low_terms small u v z
  have e₁ : 4*u^2+2*u*v+4*v^2+4*z = c := by
    apply mul_left_cancel₀ (factor_ne K)
    rw [← h₁,hr 0 (by decide),ha]
    ring
  have e₂ : u^2+6*u*v+4*v^2+z = 5*c := by
    apply mul_left_cancel₀ (factor_ne K)
    rw [← h₂,hr 1 (by decide),hb]
    ring
  have e₃ : 6*u^2+4*u*v+z = 3*c := by
    apply mul_left_cancel₀ (factor_ne K)
    rw [← h₃,hr 2 (by decide),hc]
    ring
  have hp : (7:K) = 0 := CharP.cast_eq_zero K 7
  have hu : u = v := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n:=2)
    linear_combination 3*e₁-e₂+3*e₃-(4*u^2+2*u*v+v^2+2*z-c)*hp
  subst v
  have hz : z = 2*u^2 := by
    linear_combination -2*e₁-2*e₂-3*e₃+(10*u^2+2*z-3*c)*hp
  exact ⟨rfl,hz,by linear_combination -e₁+4*hz+2*u^2*hp⟩

end Tangent

end J2.ThreeNinetyOne.Eleven
