module

public import J2.SevenTen.Convolution
public import J2.SevenTen.VariationRows
public import J2.SevenTen.Powers
public import J2.SevenTen.Eleven

/-! # Verifying the two variations and the obstruction of weight 37 -/

@[expose] public section
noncomputable section
namespace J2.SevenTen.Certificate
open Check Check.Lanes Polynomial

def linear := convolution 0 (-7) 77 16 0 E K1

def discarded (i : ℕ) : Bundle :=
  if i < 32 then 0 else product 0 16 F2 U i

def quadratic (i : ℕ) : Bundle :=
  convolution (-119) 0 7 16 16 E U i + convolution 119 (-7) 70 32 0 D K1 i

def condition : Bundle :=
  Bundle.row (K1 2) * (11 * product 0 32 K1 V 35 + product 16 16 U U 35) -
  2 * Bundle.row (U 18) * product 0 16 K1 U 19 -
  11 * Bundle.row (K2 4) * Bundle.row (V 33)

set_option maxRecDepth 64000
set_option maxHeartbeats 14000000
set_option Elab.async false

/-- Split the costly last coefficients into separate kernel checks. -/
private theorem extend_test {l n : ℕ} {F : Table} {v : ℕ → Bundle}
    (h : test l n F v = true) (he : Bundle.test 73 (takeRow l F n - v n) = true) :
    test l (n+1) F v = true := by
  simp only [test,List.range_succ,List.all_append,List.all_cons,List.all_nil,he] at *
  rw [h]
  rfl

private theorem first28 : test 16 28 U linear = true :=
  by decide +kernel
private theorem first29 : test 16 29 U linear = true :=
  extend_test first28 (by decide +kernel)
private theorem first30 : test 16 30 U linear = true :=
  extend_test first29 (by decide +kernel)
private theorem first31 : test 16 31 U linear = true :=
  extend_test first30 (by decide +kernel)
private theorem first32 : test 16 32 U linear = true :=
  extend_test first31 (by decide +kernel)
private theorem first33 : test 16 33 U linear = true :=
  extend_test first32 (by decide +kernel)
private theorem first34 : test 16 34 U linear = true :=
  extend_test first33 (by decide +kernel)
private theorem first35 : test 16 35 U linear = true :=
  extend_test first34 (by decide +kernel)
theorem first_test : test 16 36 U linear = true :=
  extend_test first35 (by decide +kernel)

private theorem part33 : test 32 33 D discarded = true :=
  by decide +kernel
private theorem part34 : test 32 34 D discarded = true :=
  extend_test part33 (by decide +kernel)
private theorem part35 : test 32 35 D discarded = true :=
  extend_test part34 (by decide +kernel)
theorem part_test : test 32 36 D discarded = true :=
  extend_test part35 (by decide +kernel)

private theorem second33 : test 32 33 V quadratic = true :=
  by decide +kernel
private theorem second34 : test 32 34 V quadratic = true :=
  extend_test second33 (by decide +kernel)
private theorem second35 : test 32 35 V quadratic = true :=
  extend_test second34 (by decide +kernel)
theorem second_test : test 32 36 V quadratic = true :=
  extend_test second35 (by decide +kernel)

theorem condition_test : Bundle.test 73 (Bundle.row L - condition) = true := by decide +kernel

end J2.SevenTen.Certificate
