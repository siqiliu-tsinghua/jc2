module

public import J2.FiveRows.Raw

/-! # Seven moments and the three folded equations in the mixed case -/

@[expose] public section
noncomputable section
namespace J2.MixedRows
open Polynomial Residue Fold FoldPlane Sixteen

abbrev Board (K : Type*) := ℕ → Series K

/-- The Jacobian, seven moments, the two outputs, and the shifted companion. -/
def cell (r k m : ℕ) : Bool :=
  decide ((r = 0 ∧ k = 0 ∧ m = 6) ∨
    (1 ≤ r ∧ r ≤ 7 ∧ k ≤ r ∧ m ≤ 6*k ∧ 6*k < precision r+m) ∨
    (r = 8 ∧ k ≤ 8 ∧ m ≤ 6*k ∧ 5*k ≤ 32+m) ∨
    (r = 9 ∧ k ≤ 12 ∧ m ≤ 6*k ∧ 5*k ≤ 48+m) ∨
    (r = 10 ∧ 5*k ≤ 72+m ∧ ¬(k = 2 ∧ m = 2) ∧ ¬(k = 6 ∧ m = 6) ∧ ¬(k = 10 ∧ m = 10)))

def Low (r m : ℕ) := r = 10 → m ≤ 11

variable {K : Type*} [Field K] {T U V : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}

theorem cell_spec : cell r k m = true ↔
    (r = 0 ∧ k = 0 ∧ m = 6) ∨
    (1 ≤ r ∧ r ≤ 7 ∧ k ≤ r ∧ m ≤ 6*k ∧ 6*k < precision r+m) ∨
    (r = 8 ∧ k ≤ 8 ∧ m ≤ 6*k ∧ 5*k ≤ 32+m) ∨
    (r = 9 ∧ k ≤ 12 ∧ m ≤ 6*k ∧ 5*k ≤ 48+m) ∨
    (r = 10 ∧ 5*k ≤ 72+m ∧ ¬(k = 2 ∧ m = 2) ∧ ¬(k = 6 ∧ m = 6) ∧ ¬(k = 10 ∧ m = 10)) := decide_eq_true_iff

theorem bounds (hl : Low r m) (hc : cell r k m = true) :
    r ≤ 10 ∧ k ≤ 16 ∧ m ≤ 72 := by
  have := cell_spec.mp hc
  unfold Low at hl
  omega

def cube (F : Series K) := Fold.row (FiveTable.square F) F (coeffs (fun _ _ _ _ => 1))

structure Rows (T : Board K) : Prop where
  sparse : ∀ r k m, Low r m → T r k m ≠ 0 → cell r k m = true
  fg : ∀ k m, Fold.row (T 8) (T 9) (coeffs (jacWeight 8 12)) k m =
    if k = 17 ∧ m = 6 then T 0 0 6 else 0
  fd : ∀ k m, m ≤ 11 → Fold.row (T 8) (T 10) (coeffs (jacWeight 8 18)) k m =
    if 11 ≤ k then 2*T 9 (k-11) m else 0
  gd : ∀ k m, m ≤ 11 → Fold.row (T 9) (T 10) (coeffs (jacWeight 12 18)) k m =
    if 11 ≤ k then 3*FiveTable.square (T 8) (k-11) m else 0
  top : FiveTable.square (T 9) 12 12 = cube (T 8) 12 12
  moments : ∀ r, 0 < r → r ≤ 7 → ∀ k m, 6*k < precision r+m →
    Fold.row (T r) (T 8) (coeffs (logWeight 8 r)) k m = 0

structure Sheet (T : Board K) (f : K[X]) (b : K) : Prop extends Rows T where
  bn : b ≠ 0
  jn : T 0 0 6 ≠ 0
  base : f.coeff 0 = b^4
  first : ∀ k, T 8 k 0 = (f^2).coeff k
  second : ∀ k, T 9 k 0 = (f^3).coeff k
  low : ∀ r, 0 < r → r ≤ 7 → T r 0 0 = b^r
  realize : ∃ P Q : Plane K, tab P = T 8 ∧ tab Q = T 9

end J2.MixedRows
