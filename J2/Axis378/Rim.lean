module

public import J2.Axis378.Source

/-! # Three entries adjacent to the highest horizontal row -/

@[expose] public section
noncomputable section
namespace J2.Axis378
open Residue Poles
open scoped Classical

open IntegralAxis IntegralThree TwoRoots MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T : Plane K} {f g A B R : Polynomial K}
    {z a b c d u v w J : K} {i j m n k e : ℕ}

variable [CharZero K]

theorem at1_23 (h : Model F G R J) :
    28*entry F 2 10*entry G 0 14 = 0 := by
  have hF := h.first.fits
  have hG := h.second.fits
  have eq : entry (jac F G) 1 23 = 28*entry F 2 10*entry G 0 14 := by
    rw [jac,entry_sub,
      hF.dx'.product hG.dy' 1 23 [(1,10)] (by decide +kernel),
      hF.dy'.product hG.dx' 1 23 [] (by decide +kernel)]
    norm_num [entry_dx,entry_dy]
    ring
  rw [← eq]
  exact h.extremes.vanish (by decide)

theorem at2_23 (h : Model F G R J) :
    -27*entry F 0 9*entry G 3 15 +
      18*entry F 2 10*entry G 1 14 = 0 := by
  have hF := h.first.fits
  have hG := h.second.fits
  have eq : entry (jac F G) 2 23 = -27*entry F 0 9*entry G 3 15 + 18*entry F 2 10*entry G 1 14 := by
    rw [jac,entry_sub,
      hF.dx'.product hG.dy' 2 23 [(1,10)] (by decide +kernel),
      hF.dy'.product hG.dx' 2 23 [(0,8),(2,9)] (by decide +kernel)]
    norm_num [entry_dx,entry_dy]
    ring
  rw [← eq]
  exact h.extremes.vanish (by decide)

theorem at0_22 (h : Model F G R J) :
    -9*entry F 0 9*entry G 1 14 +
      14*entry F 1 9*entry G 0 14 = 0 := by
  have hF := h.first.fits
  have hG := h.second.fits
  have eq : entry (jac F G) 0 22 = -9*entry F 0 9*entry G 1 14 + 14*entry F 1 9*entry G 0 14 := by
    rw [jac,entry_sub,
      hF.dx'.product hG.dy' 0 22 [(0,9)] (by decide +kernel),
      hF.dy'.product hG.dx' 0 22 [(0,8)] (by decide +kernel)]
    norm_num [entry_dx,entry_dy]
    ring
  rw [← eq]
  exact h.extremes.vanish (by decide)

theorem Model.gap (h : Model F G R J) : entry F 0 9 = 0 := by
  have hb := at1_23 h
  have hz : entry G 0 14 = 0 :=
    (mul_eq_zero.mp hb).resolve_left (mul_ne_zero (by norm_num) h.first.high)
  by_contra he
  have hc := at0_22 h
  rw [hz,mul_zero,add_zero] at hc
  have hv := (mul_eq_zero.mp hc).resolve_left (mul_ne_zero (by norm_num) he)
  have hd := at2_23 h
  rw [hv,mul_zero,add_zero] at hd
  exact mul_ne_zero (mul_ne_zero (by norm_num) he) h.second.high hd

end J2.Axis378
