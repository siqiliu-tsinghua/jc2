module

public import J2.Poles.FiveClock

/-! # Five double-root moments and two triple-root moments at degree fifteen -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive
open Polynomial Residue Poles

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R G : Plane K} {f : Polynomial K} {z J v : K} {i : ℕ}

abbrev Fifteen (P Q R : Plane K) (f : Polynomial K) (J : K) :=
  Data 2 3 5 4 15 1 P Q R f J

theorem simple_early_face (h : Face 2 3 5 4 15 P Q f J) (hi : i ≤ 7)
    (hv : Value (center z P) (center z (G*Q)) (2*1) 128 i v) : v = 0 :=
  h.five_early hi hv

theorem fifteen_two_of_tests {l : ℕ} (h : Face 2 3 5 4 15 P Q f J)
    (ht : ∀ z, f.rootMultiplicity z ≤ 2)
    (hw : ∀ j < l, Test P Q (2*15) 128 7 j) : PowerMoments f 2 3 l :=
  h.five_two_of_tests (by decide) ht hw

theorem fifteen_three_of_tests {l : ℕ} (h : Face 2 3 5 4 15 P Q f J)
    (ht : ∀ z, f.rootMultiplicity z ≤ 3)
    (hw : ∀ j < l, Test P Q (2*15) 128 6 j) : PowerMoments f 3 7 l :=
  h.five_three_of_tests (by decide) ht hw

theorem simple_early (h : Fifteen P Q R f J) (hi : i ≤ 7)
    (hv : Value (center z P) (center z (G*Q)) (2*1) 128 i v) : v = 0 :=
  simple_early_face h.toFace hi hv

theorem fifteen_two (h : Fifteen P Q R f J) (hs : TripleFourSide P 30 10)
    (ht : ∀ z, f.rootMultiplicity z ≤ 2) : PowerMoments f 2 3 5 := by
  have hw (j : ℕ) (hj : j < 5) : Test P Q (2*15) 128 7 j :=
    triple_tests (by decide) h.table h.source (by decide) (by decide) rfl rfl (q := 5) rfl
      (by decide) hs (h := 2) (by decide) (by omega) 128
  exact fifteen_two_of_tests h.toFace ht hw

theorem fifteen_three (h : Fifteen P Q R f J) (hs : TripleFourSide P 30 10)
    (ht : ∀ z, f.rootMultiplicity z ≤ 3) : PowerMoments f 3 7 2 := by
  have hw (j : ℕ) (hj : j < 2) : Test P Q (2*15) 128 6 j :=
    triple_tests (by decide) h.table h.source (by decide) (by decide) rfl rfl (q := 5) rfl
      (by decide) hs (h := 1) (by decide) (by omega) 128
  exact fifteen_three_of_tests h.toFace ht hw

end J2.TwoFiftyFive
