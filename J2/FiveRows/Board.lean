module

public import J2.FiveRows.Simple

/-! # Finite rows for simultaneous reduction at the simple cubic -/

@[expose] public section
noncomputable section
namespace J2.FiveRows
open Polynomial Residue Poles Cluster Fold FoldPlane Sixteen

abbrev Board (K : Type*) := ℕ → Series K

/-- Channel 0 records the Jacobian, 1 through 4 the power approximations,
5 the common square root, and 6, 7, 8 the two outputs and the companion. -/
def limit (r : ℕ) := if r = 7 ∨ r = 6 then 9 else if r = 5 then 2 else 6

def cell (r k m : ℕ) : Bool :=
  decide ((r = 0 ∧ k = 0 ∧ m = 6) ∨
    (1 ≤ r ∧ r ≤ 4 ∧ k ≤ r ∧ m ≤ 6*k) ∨
    (r = 5 ∧ k ≤ 3 ∧ (k = 0 → m = 0)) ∨
    (r = 6 ∧ m ≤ 6 ∧ m ≤ 6*k ∧ 5*k ≤ 32+m ∧ ¬(k = 4 ∧ m = 4)) ∨
    (r = 7 ∧ k ≤ 12 ∧ (m ≤ 6 → m ≤ 6*k ∧ 5*k ≤ 48+m) ∧ ¬(k = 8 ∧ m = 8)) ∨
    (r = 8 ∧ 5*k ≤ 72+m ∧ ¬(k = 2 ∧ m = 2) ∧ ¬(k = 6 ∧ m = 6)))

variable {K : Type*} [Field K] {T U : Board K} {f : K[X]} {b t u z : K}
    {r k m n : ℕ}

theorem cell_spec : cell r k m = true ↔
    (r = 0 ∧ k = 0 ∧ m = 6) ∨
    (1 ≤ r ∧ r ≤ 4 ∧ k ≤ r ∧ m ≤ 6*k) ∨
    (r = 5 ∧ k ≤ 3 ∧ (k = 0 → m = 0)) ∨
    (r = 6 ∧ m ≤ 6 ∧ m ≤ 6*k ∧ 5*k ≤ 32+m ∧ ¬(k = 4 ∧ m = 4)) ∨
    (r = 7 ∧ k ≤ 12 ∧ (m ≤ 6 → m ≤ 6*k ∧ 5*k ≤ 48+m) ∧ ¬(k = 8 ∧ m = 8)) ∨
    (r = 8 ∧ 5*k ≤ 72+m ∧ ¬(k = 2 ∧ m = 2) ∧ ¬(k = 6 ∧ m = 6)) := decide_eq_true_iff

theorem cell_bounds (hl : m ≤ limit r) (hc : cell r k m = true) :
    r ≤ 8 ∧ k ≤ 15 ∧ m ≤ 9 := by
  have := cell_spec.mp hc
  unfold limit at hl
  split_ifs at hl <;> omega

structure Rows (T : Board K) : Prop where
  sparse : ∀ r k m, m ≤ limit r → T r k m ≠ 0 → cell r k m = true
  fg : ∀ k m, m ≤ 9 → Fold.row (T 6) (T 7) (coeffs (jacWeight 8 12)) k m =
    if k = 17 ∧ m = 6 then T 0 0 6 else 0
  fd : ∀ k m, m ≤ 6 → Fold.row (T 6) (T 8) (coeffs (jacWeight 8 18)) k m =
    if 11 ≤ k then 2*T 7 (k-11) m else 0
  gd : ∀ k m, m ≤ 6 → Fold.row (T 7) (T 8) (coeffs (jacWeight 12 18)) k m =
    if 11 ≤ k then 3*FiveTable.square (T 6) (k-11) m else 0
  sq : ∀ k m, m ≤ 2 → FiveTable.square (T 5) k m = T 6 k m
  moments : ∀ r, 0 < r → r ≤ 4 → ∀ k m, k ≤ r+1 → m ≤ 6 → 6*k < precision r+m →
    Fold.row (T r) (T 6) (coeffs (logWeight 8 r)) k m = 0

/-- Only the rows entering the specialization of the differential
identity have to be realized by the two polynomials. -/
def Realizes (T : Board K) (f : K[X]) : Prop :=
  ∃ P W, FoldPlane.Contact P W f ∧
    (∀ k m, m ≤ 5 → tab P k m = T 6 k m) ∧
    (∀ k m, m ≤ 2 → tab W k m = T 8 k m)

structure Sheet (T : Board K) (f : K[X]) (b : K) : Prop extends Rows T where
  bn : b ≠ 0
  jn : T 0 0 6 ≠ 0
  base : f.coeff 0 = b^4
  root : ∀ k, T 5 k 0 = f.coeff k
  first : ∀ k, T 6 k 0 = (f^2).coeff k
  second : ∀ k, T 7 k 0 = (f^3).coeff k
  low : ∀ r, 0 < r → r ≤ 4 → T r 0 0 = b^r
  contact : Realizes T f

end J2.FiveRows
