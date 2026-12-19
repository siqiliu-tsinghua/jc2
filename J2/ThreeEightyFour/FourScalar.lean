module

public import J2.ThreeEightyFour.FourSquare

/-! # Four scalar moment equations in the corner parameters -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.FourOrbit
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H U V R : Plane K} {z w a b c d J : K} {f : K[X]} {i j n : ℕ}
    {p t k m u r : K}

structure Scalar (p t a b k m w u : K) (n : ℕ) : Prop where
  one : 2*w*t+(6*u+3*m)*p = 0
  two : 3 ≤ n → 2*w*t*(6*b-1)+(12*u+3*m)*a = 0
  three : 5 ≤ n → (2*w-k)*(a-p)+2*u = 0
  four : 9 ≤ n → -(4*w-k)*(a+3*b*p-p)+2*u*(6*b-1) = 0

variable [CharZero K]

theorem scalar (hc : Config p t a b)
    (hm : Moments (fixed p t a b) (upperForm p t a b) n k m w u) :
    Scalar p t a b k m w u n := by
  constructor
  · obtain ⟨L,R,he,hr,hv⟩ := hm.one
    have ht : Quot p t a b 1 0 L R := ⟨he,hr⟩
    rw [ht.single2 (by decide),ht.single1 (by decide)] at hv
    push_cast at hv
    linear_combination 3*hv/2
  · intro h
    obtain ⟨L,R,he,hr,hv⟩ := hm.two h
    have ht : Quot p t a b 2 0 L R := ⟨he,hr⟩
    rw [ht.double4 (by decide),ht.double3 (by decide)] at hv
    push_cast at hv
    apply mul_left_cancel₀ hc.nz
    linear_combination 9*hv/4
  · intro h
    obtain ⟨L,R,he,hr,hv⟩ := hm.three h
    have ht : Quot p t a b 1 2 L R := ⟨he,hr⟩
    rw [ht.single3 (by decide),ht.single2 (by decide)] at hv
    push_cast at hv
    apply mul_left_cancel₀ hc.nz
    linear_combination 3*hv/2
  · intro h
    obtain ⟨L,R,he,hr,hv⟩ := hm.four h
    have ht : Quot p t a b 2 2 L R := ⟨he,hr⟩
    rw [ht.double5 (by decide),ht.double4 (by decide)] at hv
    push_cast at hv
    apply mul_left_cancel₀ (pow_ne_zero 2 hc.nz)
    linear_combination 9*hv/4

end J2.ThreeEightyFour.FourOrbit
