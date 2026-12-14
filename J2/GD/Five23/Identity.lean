module

public import J2.GD.Five23.Certificate
public import J2.Check.Block

/-! # The recurrence checks and the weight-24 linear combination -/

@[expose] public section
noncomputable section
namespace J2.GD.Five23
open Check

set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option Elab.async false

def constraints : List Check.Sum := (List.range' 8 4).map large

def square (p : Check.Sum) : Check.Sum := mul p p

def quadratic (a b : Check.Sum) : Check.Sum :=
  add (times (1,13) (square a)) (add (times (1,2) (mul a b)) (square b))

def target : Check.Sum :=
  quadratic (square (square (root 3))) (mul (scaledBase 4 5 5) (large 7))

theorem large_checked : scaledTest 3 2 12 (scaledBase 4 5) large = true := by decide +kernel

theorem root_checked : scaledTest 1 2 4 (scaledBase 4 5) root = true := by decide +kernel

theorem weight24 : block constraints (0,1,target) (-coefficient) certificate = true := by
  decide +kernel

end J2.GD.Five23
