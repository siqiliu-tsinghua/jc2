module

public import J2.Fourteen360.Index

/-! # Eight layers of the radial equation and the centered coefficients -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Fold

variable {K : Type*} [Field K] {F G : Series K} {P Q : Plane K}
    {L b e J : K} {k m i j : ℕ}

def admissible (r k m : ℕ) : Bool := decide (
  (r = 0 ∧ k ≤ 6 ∧ m ≤ 6*k ∧ 5*k ≤ 21+m) ∨
  (r = 1 ∧ k ≤ 10 ∧ m ≤ 6*k ∧ 5*k ≤ 35+m ∧ ¬(m = 6 ∧ k = 4)))

def delay (U : ℕ → K) : ℕ → K
  | 0 => 0
  | m+1 => U m

def undo (L : K) (U : ℕ → K) : ℕ → K
  | 0 => U 0
  | m+1 => U (m+1)-L*undo L U m

def conv (U V : ℕ → K) (m : ℕ) :=
  ∑ j ∈ Finset.range (m+1), U j * V (m-j)

def second (F : Series K) (m : ℕ) := 12*F 2 m*F 0 0 - 5*conv (F 1) (F 1) m

def third (F : Series K) (m : ℕ) :=
  27*F 3 m*F 0 0^2 - 18*conv (F 1) (F 2) m*F 0 0 + 5*conv (conv (F 1) (F 1)) (F 1) m

def leftSide (F G : Series K) (L : K) (k m : ℕ) :=
  Fold.row F G (coeffs (kernel 9 15)) k m + L*delay (Fold.row F G (coeffs (kernel 12 20)) k) m

def lead (F G : Series K) := 3 * F 4 0 * G 7 0

def rightSide (F G : Series K) (L : K) (k m : ℕ) :=
  if k = 11 then lead F G * ↑((6:ℕ).choose m) * L^m else 0

structure Rows (F G : Series K) (L : K) : Prop where
  first : ∀ k m, m ≤ 8 → F k m ≠ 0 → admissible 0 k m
  second : ∀ k m, m ≤ 8 → G k m ≠ 0 → admissible 1 k m
  jac : ∀ k m, k ≤ 15 → m ≤ 8 → leftSide F G L k m = rightSide F G L k m
  quadratic : ∀ m, 5 ≤ m → m ≤ 8 → Fourteen360.second F m = 0
  cubic : ∀ m, 5 ≤ m → m ≤ 8 → undo L (undo L (third F)) m = 0

structure Actual (F G : Series K) (L : K) : Prop extends Rows F G L where
  left : F 0 0 ≠ 0
  right : G 0 0 ≠ 0
  top : F 4 0 ≠ 0
  unit : L ≠ 0

end J2.Fourteen360
