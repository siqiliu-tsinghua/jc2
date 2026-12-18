module

public import J2.Axis378.Rim

/-! # Nonvanishing in the second position of the sloping edge -/

@[expose] public section
noncomputable section
namespace J2.Axis378
open Residue Poles
open scoped Classical

open IntegralAxis IntegralThree TwoRoots MvPolynomial
variable {K : Type*} [Field K] {P Q H U V F G T : Plane K} {f g A B R : Polynomial K}
    {z a b c d u v w J : K} {i j m n k e : ℕ}

variable [CharZero K]

theorem at5_21 (h : Model F G R J) :
    -16*entry F 2 10*entry G 4 12 +
      24*entry F 3 7*entry G 3 15 = 0 := by
  have hF := h.first.fits
  have hG := h.second.fits
  have eq : entry (jac F G) 5 21 = -16*entry F 2 10*entry G 4 12 + 24*entry F 3 7*entry G 3 15 := by
    rw [jac,entry_sub,
      hF.dx'.product hG.dy' 5 21 [(1,10),(2,7)] (by decide +kernel),
      hF.dy'.product hG.dx' 5 21 [(2,9),(3,6)] (by decide +kernel)]
    norm_num [entry_dx,entry_dy]
    ring
  rw [← eq]
  exact h.extremes.vanish (by decide)

theorem at6_18 (h : Model F G R J) :
    -32*entry F 2 10*entry G 5 9 +
      8*entry F 3 7*entry G 4 12 +
      48*entry F 4 4*entry G 3 15 = 0 := by
  have hF := h.first.fits
  have hG := h.second.fits
  have eq : entry (jac F G) 6 18 = -32*entry F 2 10*entry G 5 9 + 8*entry F 3 7*entry G 4 12 + 48*entry F 4 4*entry G 3 15 := by
    rw [jac,entry_sub,
      hF.dx'.product hG.dy' 6 18 [(1,10),(2,7),(3,4)] (by decide +kernel),
      hF.dy'.product hG.dx' 6 18 [(2,9),(3,6),(4,3)] (by decide +kernel)]
    norm_num [entry_dx,entry_dy]
    ring
  rw [← eq]
  exact h.extremes.vanish (by decide)

theorem at8_12 (h : Model F G R J) :
    -64*entry F 2 10*entry G 7 3 -
      24*entry F 3 7*entry G 6 6 +
      16*entry F 4 4*entry G 5 9 +
      56*entry F 5 1*entry G 4 12 = 0 := by
  have hF := h.first.fits
  have hG := h.second.fits
  have eq : entry (jac F G) 8 12 = -64*entry F 2 10*entry G 7 3 - 24*entry F 3 7*entry G 6 6 + 16*entry F 4 4*entry G 5 9 + 56*entry F 5 1*entry G 4 12 := by
    rw [jac,entry_sub,
      hF.dx'.product hG.dy' 8 12 [(1,10),(2,7),(3,4),(4,1)] (by decide +kernel),
      hF.dy'.product hG.dx' 8 12 [(2,9),(3,6),(4,3),(5,0)] (by decide +kernel)]
    norm_num [entry_dx,entry_dy]
    ring
  rw [← eq]
  exact h.extremes.vanish (by decide)

theorem at9_9 (h : Model F G R J) :
    -80*entry F 2 10*entry G 8 0 -
      40*entry F 3 7*entry G 7 3 +
      40*entry F 5 1*entry G 5 9 = 0 := by
  have hF := h.first.fits
  have hG := h.second.fits
  have eq : entry (jac F G) 9 9 = -80*entry F 2 10*entry G 8 0 - 40*entry F 3 7*entry G 7 3 + 40*entry F 5 1*entry G 5 9 := by
    rw [jac,entry_sub,
      hF.dx'.product hG.dy' 9 9 [(2,7),(3,4),(4,1)] (by decide +kernel),
      hF.dy'.product hG.dx' 9 9 [(2,9),(3,6),(4,3),(5,0)] (by decide +kernel)]
    norm_num [entry_dx,entry_dy]
    ring
  rw [← eq]
  exact h.extremes.vanish (by decide)

theorem at11_3 (h : Model F G R J) :
    -32*entry F 4 4*entry G 8 0 +
      8*entry F 5 1*entry G 7 3 = 0 := by
  have hF := h.first.fits
  have hG := h.second.fits
  have eq : entry (jac F G) 11 3 = -32*entry F 4 4*entry G 8 0 + 8*entry F 5 1*entry G 7 3 := by
    rw [jac,entry_sub,
      hF.dx'.product hG.dy' 11 3 [(4,1)] (by decide +kernel),
      hF.dy'.product hG.dx' 11 3 [(4,3),(5,0)] (by decide +kernel)]
    norm_num [entry_dx,entry_dy]
    ring
  rw [← eq]
  exact h.extremes.vanish (by decide)

theorem at12_0 (h : Model F G R J) :
    -8*entry F 5 1*entry G 8 0 ≠ 0 := by
  have hF := h.first.fits
  have hG := h.second.fits
  have eq : entry (jac F G) 12 0 = -8*entry F 5 1*entry G 8 0 := by
    rw [jac,entry_sub,
      hF.dx'.product hG.dy' 12 0 [] (by decide +kernel),
      hF.dy'.product hG.dx' 12 0 [(5,0)] (by decide +kernel)]
    norm_num [entry_dx,entry_dy]
    ring
  rw [← eq]
  exact h.extremes.top

theorem Model.corner (h : Model F G R J) : entry F 3 7 ≠ 0 := by
  intro hb
  have h₅ := at5_21 h
  have h₆ := at6_18 h
  have h₈ := at8_12 h
  have h₉ := at9_9 h
  have h₁ := at11_3 h
  have hz := at12_0 h
  have hm := right_ne_zero_of_mul hz
  have ha := h.first.high
  rw [hb,mul_zero,zero_mul,add_zero] at h₅
  have hf := (mul_eq_zero.mp h₅).resolve_left (mul_ne_zero (by norm_num) ha)
  rw [hb,mul_zero,zero_mul,sub_zero,hf,mul_zero,add_zero] at h₈
  rw [hb,mul_zero,zero_mul,sub_zero] at h₉
  rw [hb,mul_zero,zero_mul,add_zero] at h₆
  have hh : 560*entry F 2 10*entry F 4 4*entry G 8 0 = 0 := by
    linear_combination -20*entry F 2 10*h₁ - 5/2*entry F 5 1*h₈ + entry F 4 4*h₉
  have hc := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hm)).resolve_left
    (mul_ne_zero (by norm_num) ha)
  rw [hc,mul_zero,zero_mul,add_zero] at h₆
  have hg := (mul_eq_zero.mp h₆).resolve_left (mul_ne_zero (by norm_num) ha)
  rw [hg,mul_zero,add_zero] at h₉
  exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hm h₉

end J2.Axis378
