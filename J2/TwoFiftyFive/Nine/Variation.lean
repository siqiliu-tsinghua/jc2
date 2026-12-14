module

public import J2.TwoFiftyFive.Nine.Signature

/-! # First variation and the necessary relation on five consecutive coefficients -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial

variable {K : Type*} [Field K] {B a b c d a' b' c' d' : K}
open Moment (hankel skew)
variable {l v z L : K}

def minor {R : Type*} [CommRing R] (l a b c : R) := l*c-a*b
def cubic {R : Type*} [CommRing R] (l a b c d : R) := 2*l*a*d-3*l*b*c-2*a^2*c+3*a*b^2

def obstruction {R : Type*} [CommRing R] (l a b c d : R) :=
  2*hankel a b c*cubic l a b c d-3*skew a b c d*minor l a b c

/-- First variation, with denominators cleared. -/
structure Variation (L v z l a b c d a' b' c' d' : K) : Prop where
  first : 2*a' = 2*L*a-z*l
  second : 2*b' = 2*(L-v)*b-3*z*a
  third : 2*c' = 2*(L-2*v)*c-5*z*b
  fourth : 2*d' = 2*(L-3*v)*d-7*z*c

theorem Variation.derivatives (h : Variation L v z l a b c d a' b' c' d') :
    2*dHankel a b c a' b' c' = (4*L-4*v)*hankel a b c-z*minor l a b c ∧
    2*dSkew a b c d a' b' c' d' = (6*L-6*v)*skew a b c d-z*cubic l a b c d := by
  constructor
  · unfold dHankel hankel minor
    linear_combination c*h.first-2*b*h.second+a*h.third
  unfold dSkew skew cubic
  linear_combination (2*a*d-3*b*c)*h.first+(6*b^2-3*a*c)*h.second-3*a*b*h.third+a^2*h.fourth

theorem Signature.obstruction [CharZero K] (h : Signature B a b c d a' b' c' d')
    (ht : Variation L v z l a b c d a' b' c' d') (hl : B*(4*L+7*v) = 6)
    (ha : a ≠ 0) (hh : hankel a b c ≠ 0) :
    Nine.obstruction l a b c d = 0 := by
  obtain ⟨he,hf⟩ := ht.derivatives
  have hn : B*z ≠ 0 := by
    intro hz
    have h₁ : 2*B*L = 6 := by
      apply mul_right_cancel₀ ha
      linear_combination 2*h.first-B*ht.first+l*hz
    have h₂ : 4*B*L-4*B*v = 12 := by
      apply mul_right_cancel₀ hh
      linear_combination 2*h.second-B*he+minor l a b c*hz
    have : (24:K) = 0 := by linear_combination 4*hl+7*h₂-22*h₁
    exact (by norm_num : (24:K) ≠ 0) this
  apply mul_left_cancel₀ hn
  rw [mul_zero,Nine.obstruction]
  linear_combination 2*B*hankel a b c*hf-3*B*skew a b c d*he-
    4*hankel a b c*h.third+6*skew a b c d*h.second

end J2.TwoFiftyFive.Nine
