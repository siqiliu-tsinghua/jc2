module

public import J2.FourHundred.FifteenThreeSlots

/-! # The two odd coefficients in the quadratic basis -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

variable [CharZero K] {τ h s r c : K[X]}

def factorL (h s c a v : K[X]) := 270*c-45*h^2+108*a*s+162*v
def factorD (s c a w : K[X]) := -45*s^2+108*a*c+81*w

def restOne (τ h a : K[X]) := (15*τ-12*a)*h^3
def restTwo (τ h s r c a v : K[X]) :=
  -90*s*c*h+45*τ*h^2*r+20*s*h^3-12*a*(3*s^2*h+3*h^2*r-τ*h^3)-54*v*s*h

def firstSlot (τ h s r c a v w : K[X]) :=
  r*factorL h s c a v+h*factorD s c a w+restOne τ h a

def secondSlot (τ h s r c a v w : K[X]) :=
  r*(factorD s c a w-45*h*r)+restTwo τ h s r c a v

theorem slot_one (e : Input U (3*τ) h (3*τ^2+s) (h*τ+r) (τ^3+s*τ+c)) (a b v w u : K) :
    6561*coeffX (model U a b v w u) 11 =
      27*firstSlot τ h s r c (C a*X) (C v*X^3) (C w*X^4) := by
  rw [e.slot_11,row_5_11,row_4_9,row_3_7,row_2_5,row_1_3,row_0_1]
  unfold firstSlot factorL factorD restOne
  ring

theorem slot_two (e : Input U (3*τ) h (3*τ^2+s) (h*τ+r) (τ^3+s*τ+c)) (a b v w u : K) :
    6561*(coeffX (model U a b v w u) 13+τ*coeffX (model U a b v w u) 11) =
      27*secondSlot τ h s r c (C a*X) (C v*X^3) (C w*X^4) := by
  rw [mul_add,mul_left_comm 6561 τ,slot_one e,e.slot_13,row_5_13,row_4_11,row_3_9,
    row_2_7,row_1_5,row_0_3]
  unfold firstSlot secondSlot factorL factorD restOne restTwo
  ring

end J2.FourHundred.FifteenThree
