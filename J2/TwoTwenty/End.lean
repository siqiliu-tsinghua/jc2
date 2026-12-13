module

public import J2.TwoTwenty.Tests
public import J2.TwoTwenty.Verify.Data

/-! # Exclusion of the ninefold branch at (165, 220) -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Verify

theorem tests (E : Type*) [Field E] [CharP E 31] : Tests E where
  ten _ := ten_ok checkedTen
  two _ := two_ok checkedTwo
  mixed _ _ _ := mixed_ok checkedMixed
  exceptional _ := exceptional_ok checkedDirection

theorem exclude {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K} (h : Branch P Q H z 55 3 4 45 10 5 1 5 4 9) : False :=
  exclude_using h tests

end J2.TwoTwenty
