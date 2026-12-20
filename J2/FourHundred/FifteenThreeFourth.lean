module

public import J2.FourHundred.FifteenThreeOuterPoint
public import J2.FourHundred.FifteenThreeAngle
import J2.FourHundred.FifteenThreeFourthJet2
import J2.FourHundred.FifteenThreeFourthJet3

/-! # The septuple centre of the fourth-root split -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

namespace Fourth

theorem tip (h : Chart P Q 3 5 5 7 7) : Tie P Q 3 5 7 3 5 := by
  obtain ⟨_,_,path,_,ht⟩ := h.forced (a := 3) (b := 5)
    (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial h (by decide)
  exact ht

theorem tip_min (h : Chart P Q 3 5 5 7 7)
    (hv : Value Q (y K^p*G*P^2) 35 128 j v) (hn : v ≠ 0)
    (hp : p ≤ 11) : 24+3*p ≤ 5*j := by
  have e := tip h
  have := power_min (by decide) e.ap e.bp e.first e.second hv hn (by omega)
  omega

theorem tip_2 (h : Chart P Q 3 5 5 7 7)
    (hv : Value Q (y K^2*P^2) 35 128 6 0) : False :=
  h.weighted_swapped (tip h) FifteenThreeFourthJet2.test (δ := 4) (w := 2) (t := 2)
    (i := 6) (N := 128) rfl (by decide) rfl (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) hv

theorem tip_7 (h : Chart P Q 3 5 5 7 7)
    (hv : Value Q (y K^7*P^2) 35 128 9 0) : False :=
  h.weighted_swapped (tip h) FifteenThreeFourthJet3.test (δ := 4) (w := 7) (t := 2)
    (i := 9) (N := 128) rfl (by decide) rfl (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) rfl (by decide) hv

end Fourth


end J2.FourHundred.FifteenThree
