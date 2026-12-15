module

public import J2.FivePair.Small
public import J2.FivePair.Low
public import J2.Poles.Five
public import J2.Poles.Face

/-! # The three local rows at a direct fivefold point -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

variable {L M H U V W : Plane K → K}


structure BranchRows (P Q : Plane K) (L M H : Plane K → K) : Prop where
  first : Bound (inward 3 4) P (-60)
  second : Bound (inward 3 4) Q (-75)
  five : Functional P Q 20 256 5 L
  six : Functional P Q 20 256 6 M
  nine : Functional (P^2) (Q^2) 40 256 9 H

namespace BranchRows

theorem exists_at [CharZero K] [IsAlgClosed K] (g : Face 4 5 4 3 12 P Q f J) (hz : f.rootMultiplicity z = 5) :
    ∃ L M H, BranchRows (center z P) (center z Q) L M H := by
  have ch := g.chart hz (by decide)
  obtain ⟨A,B,path,_,h⟩ := ch.forced (a := 3) (b := 4) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial ch (by decide)
  obtain ⟨L,hL⟩ := Functional.exists_at g.first g.monic g.degree (by decide) (by decide)
    (by decide : 5 < 256) hz (by decide) Q
  obtain ⟨M,hM⟩ := Functional.exists_at g.first g.monic g.degree (by decide) (by decide)
    (by decide : 6 < 256) hz (by decide) Q
  obtain ⟨H,hH⟩ := Functional.exists_at (show border (P^2) = f^8 by rw [map_pow,g.first,← pow_mul])
    g.monic g.degree (by decide) (by decide) (by decide : 9 < 256) hz (by decide) (Q^2)
  rw [map_pow,map_pow] at hH
  exact ⟨L,M,H,h.first,h.second,hL,hM,hH⟩

variable (h : BranchRows P Q L M H)
include h

theorem vanish_y : L (y K) = 0 := by
  have hy := h.five.before (n := 25) h.first h.second (by decide)
    (in_y 1) (by decide) (by decide)
  rwa [mul_one] at hy

theorem vanish_x (hL : L 1 = 0) (G : Plane K) : M (x K*G) = 0 :=
  (h.six.step h.five (by decide) G).trans (h.five.constant h.first h.second hL G)

theorem vanish_high (hj : 3 ≤ j) (hj' : j ≤ 4) : M (y K^j) = 0 := by
  apply h.six.before (n := 25) (j := 3*j) h.first h.second (by decide) _
    (by omega) (by omega)
  rw [map_pow,zoom,subst_y,mul_pow,← pow_mul]
  exact dvd_mul_right _ _

theorem shift3 (t : K) :
    M (center t (y K^3)) = 3*t*M (y K^2)+3*t^2*M (y K)+t^3*M 1 := by
  rw [h.six.shift3 (by decide),h.vanish_high le_rfl (by decide),zero_add]

theorem shift4 (t : K) :
    M (center t (y K^4)) = 6*t^2*M (y K^2)+4*t^3*M (y K)+t^4*M 1 := by
  rw [h.six.shift4 (by decide),h.vanish_high (by decide) le_rfl,h.vanish_high le_rfl (by decide)]
  ring

end BranchRows

end J2.FivePair
