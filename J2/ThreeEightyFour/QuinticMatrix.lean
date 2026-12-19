module

public import J2.ThreeEightyFour.QuinticLinear

/-! # The 46-column coefficient matrix and tests for a polynomial left inverse -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow Check.Box

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {f G : K[X]} {i : ℕ}

omit [IsAlgClosed K] [CharZero K]
variable {t u p q r s : K[X]} {n : ℕ} {a d : K}

namespace Linear
open Fit

abbrev Slope := ℕ → ℕ → ℤ

def left (n : ℕ) : Slope := fun i j =>
  6*((i:ℤ)-15) - (5-(n:ℤ))*((j:ℤ)-18)
def right (n : ℕ) : Slope := fun i j =>
  (6-(n:ℤ))*((j:ℤ)-15) - 5*((i:ℤ)-18)

def block (o d j : ℕ) (c : Slope) (F : ℕ → Form) : Form :=
  Form.total (fun i => if i < d ∧ 3 ∣ j-i then
    (Form.int (c i (j-i))*F ((j-i)/3))*marker (o+i) else 0) (j+1)

def jac (n j : ℕ) : Form :=
  block 0 16 j (left n) large + block 16 19 j (right n) small

def mask1 (j : ℕ) : Form :=
  block 0 16 j (fun _ _ => 1) t1 + block 35 4 j (fun _ _ => -5) small

def mask2 (j : ℕ) : Form :=
  block 0 16 j (fun _ _ => 2) u1 + block 39 7 j (fun _ _ => -5) small

def allowed (n i : ℕ) : Bool :=
  if i < 16 then decide (n ≤ 3*i ∧ 2*i ≤ 25+n ∧ (n = 5 → i ≠ 15))
  else if i < 35 then decide (n ≤ 3*(i-16) ∧ 2*(i-16) ≤ 30+n ∧ (n = 1 → i ≠ 19))
  else true

def row (n j : ℕ) : Form :=
  if j < 34 then jac n j
  else if j < 43 then if j-34 < depth 1 n then mask1 (j-34) else 0
  else if j < 54 then if j-43 < depth 2 n then mask2 (j-43) else 0
  else if allowed n (j-54) then 0 else marker (j-54)

abbrev Mix := List (ℕ × ℕ)

def combine (n : ℕ) : Mix → Form
  | [] => 0
  | (j,x)::l => digits x * row n j + combine n l

def check (n i : ℕ) (l : Mix) (q : Check.Packed.Codes) :=
  Form.test (27,1,1) 43 1242 (combine n l - marker i - modulus*Form.code q)

end Linear

end J2.ThreeEightyFour.Quintic
