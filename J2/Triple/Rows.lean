module

public import J2.Triple.Normalize

/-! # Comparing the x³, x² and x coefficients -/

@[expose] public section
noncomputable section
namespace J2.Triple

variable {K : Type*} [Field K] {P Q W : Plane K} {μ : K}

theorem System.vanish (h : System P Q W μ) (i j : ℕ) (hi : i < 4) (hj : 0 < j) :
    entry (jac P Q) i j = 0 := by
  rw [h.equation,entry_add,entry_xy_one,ite_eq_right (by omega),zero_add]
  exact offset_zero h.offset (Or.inl hj)

variable [CharZero K]

local notation "a" => entry Q 1 2
local notation "b" => entry Q 0 1
local notation "L" => entry Q 0 2
local notation "e" => entry Q 0 3
local notation "N" => entry P 1 0

/-- Expand the rectangular convolution and discard entries outside both support bounds. -/
local macro "compare_at " i:num j:num " using " h:ident " in " t:ident : tactic =>
  `(tactic| (
    have $t := ($h).vanish $i $j (by decide) (by decide)
    norm_num [entry_jac,Finset.sum_range_succ] at $t:ident
    simp (disch := decide) only [($h).left_zero,($h).right_zero,($h).p31,($h).p20,($h).p21,
      ($h).q21,($h).q10,mul_zero,zero_mul,zero_add,add_zero,mul_one,one_mul] at $t:ident))

theorem System.q11 (h : System P Q W μ) : entry Q 1 1 = 0 := by
  compare_at 3 1 using h in ht
  linear_combination (1/2) * ht

theorem System.p22 (h : System P Q W μ) : entry P 2 2 = 5*a/2 := by
  compare_at 3 2 using h in ht
  linear_combination (-1/2) * ht

theorem System.p11 (h : System P Q W μ) : entry P 1 1 = 3*b-a*μ := by
  compare_at 2 1 using h in ht
  simp only [h.p22] at ht
  linear_combination (-1) * ht

theorem System.p12 (h : System P Q W μ) : entry P 1 2 = 2*L := by
  compare_at 2 2 using h in ht
  simp only [h.q11,h.p22] at ht
  linear_combination (-1/3) * ht

theorem System.p13 (h : System P Q W μ) : entry P 1 3 = a^2+9*e/5 := by
  compare_at 2 3 using h in ht
  simp only [h.p22] at ht
  linear_combination (-1/5) * ht

theorem System.p01 (h : System P Q W μ) : entry P 0 1 = a*N := by
  compare_at 1 1 using h in ht
  simp only [h.q11,h.p11,h.p12] at ht
  linear_combination (-1/2) * ht

theorem System.p02 (h : System P Q W μ) : entry P 0 2 = 3*μ*e/20+2*a*b-a^2*μ := by
  compare_at 1 2 using h in ht
  simp only [h.q11,h.p22,h.p11,h.p12,h.p13] at ht
  linear_combination (-1/4) * ht

theorem System.p03 (h : System P Q W μ) : entry P 0 3 = 5*a*L/3 := by
  compare_at 1 3 using h in ht
  simp only [h.q11,h.p22,h.p12,h.p13] at ht
  linear_combination (-1/6) * ht

theorem System.p04 (h : System P Q W μ) : entry P 0 4 = 33*a*e/20-a^3/8 := by
  compare_at 1 4 using h in ht
  simp only [h.p22,h.p13] at ht
  linear_combination (-1/8) * ht

theorem System.fifth (h : System P Q W μ) : 5*a^4-36*a^2*e+54*e^2 = 0 := by
  compare_at 0 5 using h in ht
  simp only [h.p13,h.p04] at ht
  linear_combination (10) * ht

theorem System.fourth (h : System P Q W μ) : L*(5*a^2-16*e) = 0 := by
  compare_at 0 4 using h in ht
  simp only [h.p12,h.p13,h.q11,h.p03,h.p04] at ht
  linear_combination (-5/3) * ht

theorem System.second (h : System P Q W μ) : N*(3*e-a^2)+L*(8*b-7*μ*a) = 0 := by
  compare_at 0 2 using h in ht
  simp only [h.p11,h.p12,h.q11,h.p01,h.p02,h.p03] at ht
  linear_combination (1) * ht

theorem System.point (h : System P Q W μ) : N*(b-μ*a) ≠ 0 := by
  have ht := congrArg (fun F => entry F 0 0) h.equation
  norm_num [entry_jac,Finset.sum_range_succ,entry_add,entry_xy_one,h.p01,h.q10] at ht
  apply mt _ h.constant
  intro he
  linear_combination he - ht

end J2.Triple
