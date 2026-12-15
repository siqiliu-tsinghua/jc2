module

public import J2.ElevenFive.Variation

/-! # Covariance of homogeneous Jacobian rows under a first variation -/

@[expose] public section
noncomputable section
namespace J2.ElevenThird
open Polynomial GD ElevenFive

variable {K : Type*} [Field K] {A B p q S T U V N Z F G f g l R L W H I : K[X]}
    {κ J u v a b c d r : K} {i j k m n : ℕ}


/-- Coefficient of the bracket on two homogeneous rows of weights i and j. -/
def pair (i j : ℕ) (f g : K[X]) : K[X] :=
  i*f*derivative g-j*derivative f*g

def move (U V : K[X]) (i : ℕ) (f : K[X]) := U*derivative f-i*V*f

def act (U V : K[X]) (i : ℕ) (f : K[X]) :=
  U*derivative f+(derivative U-i*V)*f

theorem commute (U V f g : K[X]) (i j : ℕ) :
    act U V (i+j+1) (pair (i+1) (j+1) f g) =
      pair i (j+1) (move U V (i+1) f) g +
      pair (i+1) j f (move U V (j+1) g) := by
  simp only [act,pair,move,map_sub,map_add,derivative_mul,derivative_natCast,
    derivative_one,Nat.cast_add,Nat.cast_one]
  ring

def row₁ (A B p q : K[X]) := pair 2 5 p B + pair 3 4 A q
def row₂ (A B p q : K[X]) := pair 1 5 p B + pair 3 3 A q
def row₃ (A B p q : K[X]) := pair 0 5 p B + pair 3 2 A q

def mixed (p q S T : K[X]) := pair 1 4 S q + pair 2 3 p T

def Third (A B p q S T R L : K[X]) :=
  row₃ A B R L + mixed p q S T = 0

theorem act_add (U V f g : K[X]) (i : ℕ) :
    act U V i (f+g) = act U V i f + act U V i g := by
  simp only [act,map_add,mul_add]
  ring

theorem act_zero (U V : K[X]) (i : ℕ) : act U V i 0 = 0 := by simp [act]

theorem first (hp : p = move U V 3 A) (hq : q = move U V 5 B)
    (h : Variation 7 A B p q) :
    row₂ A B (move U V 2 p) (move U V 4 q) + 2*pair 2 4 p q = 0 := by
  have hh : row₁ A B p q = 0 := by
    unfold Variation at h
    norm_num [row₁,pair] at h ⊢
    linear_combination h
  have h₁ := commute U V p B 1 4
  have h₂ := commute U V A q 2 3
  change act U V 6 (pair 2 5 p B) = _ at h₁
  change act U V 6 (pair 3 4 A q) = _ at h₂
  have he := congrArg (act U V 6) hh
  rw [row₁,act_add,h₁,h₂,← hp,← hq,act_zero] at he
  unfold row₂
  linear_combination he

theorem second (hp : p = move U V 3 A) (hq : q = move U V 5 B) (S T : K[X]) :
    act U V 5 (row₂ A B S T) = row₃ A B (move U V 1 S) (move U V 3 T) +
      mixed p q S T := by
  rw [row₂,act_add,commute U V S B 0 4,commute U V A T 2 2,← hp,← hq]
  unfold row₃ mixed
  ring

theorem row₃_lin (A B R L S T f g : K[X]) :
    row₃ A B (6*R-6*S+2*f) (6*L-6*T+2*g) =
      6*row₃ A B R L-6*row₃ A B S T+2*row₃ A B f g := by
  simp only [row₃,pair,map_add,map_sub,derivative_mul,derivative_ofNat]
  ring

def residual (U V : K[X]) (n : ℕ) (p S R : K[X]) :=
  6*R-6*move U V n S+2*move U V n (move U V (n+1) p)

theorem transport (hp : p = move U V 3 A) (hq : q = move U V 5 B)
    (hl : Variation 7 A B p q) (hs : Second A B p q S T) (ht : Third A B p q S T R L) :
    Variation 5 A B (residual U V 1 p S R) (residual U V 3 q T L) := by
  have h₂ : row₂ A B S T + pair 2 4 p q = 0 := by
    unfold Second at hs
    norm_num [row₂,pair]
    linear_combination hs
  have h₁ := first hp hq hl
  have hm : act U V 5 (pair 2 4 p q) =
      mixed p q (move U V 2 p) (move U V 4 q) := commute U V p q 1 3
  have hd := congrArg (act U V 5) h₂
  rw [act_add,second hp hq,hm,act_zero] at hd
  have he := congrArg (act U V 5) h₁
  rw [act_add,second hp hq,two_mul,act_add,hm,act_zero] at he
  have hh : row₃ A B (residual U V 1 p S R) (residual U V 3 q T L) = 0 := by
    rw [residual,residual,row₃_lin]
    unfold Third at ht
    linear_combination 6*ht-6*hd+2*he
  unfold Variation
  norm_num [row₃,pair] at hh ⊢
  linear_combination hh

end J2.ElevenThird
