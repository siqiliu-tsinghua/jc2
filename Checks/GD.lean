module

import J2.GD.Sieve
import J2.GD.Local

/-! Independent arithmetic tests and small reverse tables, evaluated by the kernel. -/

open J2 Opposite

example : (before 33 12 3 2).length = 16 := by decide +kernel

example : labels 33 12 3 2 =
    [⟨1,2,9,9,[3]⟩, ⟨1,2,9,3,[9]⟩, ⟨1,2,9,0,[9,3]⟩, ⟨1,2,9,0,[12]⟩,
      ⟨2,5,6,6,[3]⟩, ⟨2,5,6,0,[6]⟩, ⟨3,8,3,3,[3]⟩] := by decide +kernel

example : labels 21 7 7 5 = [⟨1,2,7,0,[7]⟩] := by decide +kernel

example : (before 36 12 12 3).length = 8 := by decide +kernel

example : labels 36 12 12 3 = [⟨1,2,12,0,[12]⟩, ⟨2,5,12,4,[4]⟩] := by decide +kernel

example : labels 36 9 9 7 = [⟨1,3,9,0,[9]⟩, ⟨1,2,18,0,[9]⟩] := by decide +kernel

example {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : J2.Plane K}
    {r s a b : ℕ} (h : Normal P Q r s a b) :
    b+2*a.gcd b ≤ a ∧ a/a.gcd b+b ≤ a+1 := ⟨reduced_gap h,second_bound h⟩

example : (Sieve.Edge.mk 21 7 7 2 7 5 2).positive 3 5 =
    [(0,[2,1])] := by decide +kernel

example : (Sieve.Edge.mk 21 7 7 2 7 5 3).positive 2 5 =
    [(0,[3])] := by decide +kernel

example : (Sieve.Edge.mk 36 12 4 1 12 3 8).positive 2 3 =
    [] := by decide +kernel

example : (Sieve.Edge.mk 36 12 7 2 12 5 4).positive 2 3 =
    [] := by decide +kernel

example : (Sieve.Edge.mk 33 12 3 1 3 2 8).positive 2 3 =
    [(0,[8,1,1,1])] := by decide +kernel
