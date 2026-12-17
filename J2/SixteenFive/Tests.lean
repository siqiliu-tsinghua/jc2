module

public import J2.SixteenFive.Certificate
public import J2.Check.Frobenius

/-! # Integer certificates for a fivefold corner at weights 24 and 20 -/

@[expose] public section
noncomputable section
namespace J2.SixteenFive
open Check GD GD.Five23

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option Elab.async false

def minor (i : ℕ) := minus (mul (rows i) (rows (i+2))) (Five23.square (rows (i+1)))

def fourth := Five23.square (Five23.square (rows 3))

def first := minus (times (1,36) (mul (minor 3) (Five23.square (minor 3))))
  (mul fourth (minus fourth (mul (scaledBase 4 5 5) (large 7))))

def second := add (times (1,12) (Five23.square (minor 4))) (mul (Five23.square (rows 4)) fourth)

theorem rows_checked : scaledTest 1 2 7 (scaledBase 4 5) rows = true := by decide +kernel

theorem weight24 : block constraints (0,1,first) (-factor24) cert24 = true := by decide +kernel

theorem weight20 : block constraints (0,1,second) (-factor20) cert20 = true := by decide +kernel

end J2.SixteenFive
