module

public import J2.ThreeEightyFour.Numbers

/-! # The missing seventh, eighth and ninth coefficients determine the ratio -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Half
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
    {x y z d j a : K} {f g : K[X]}

/-- The second coefficient of the cube root has been scaled to one.
The last equation reads the bracket at the origin. -/
structure Normal (x z d j : K) : Prop where
  seven : d*z-3*x^2*z-3*x-x*z^2-3*z = 0
  eight : 4*d*(4*d+3*x^4+24*x^2+4*x*z+6) -
    12*(x^3+6*x+z)*(d*x+3*x+z) - 20*(x^2+1)*(6*d-9*x^2-6+z^2) = 0
  nine : 4*d*(d*x+3*x+z) - 4*(x^3+6*x+z)*(6*d-9*x^2-6+z^2) = 0
  value : 45*j = -8*d*(6*d-9*x^2-6+z^2)

theorem even (h : Normal x 0 d j) : small j = 0 := by
  have hx : x = 0 := by linear_combination -h.seven/3
  subst x
  have hd : 2*d^2-12*d+15 = 0 := by linear_combination h.eight/8
  have hj : j = 8-16*d/3 := by linear_combination (h.value-24*hd)/45
  rw [hj]
  unfold small
  linear_combination 128*hd/3

theorem odd (h : Normal (a*z) z d j) (hz : z ≠ 0) : large j = 0 := by
  have hd : d = 3*a^2*z^2+a*z^2+3+3*a := by
    apply mul_left_cancel₀ hz
    linear_combination h.seven
  subst d
  have hp : 12*a^2*z^2-18*a^2+12*a*z^2+4*z^2+3 = 0 := by
    linear_combination -h.eight/8
  have hq : 33*a^3*z^2-9*a^3+33*a^2*z^2+81*a^2+11*a*z^2+69*a+z^2+9 = 0 := by
    apply mul_left_cancel₀ hz
    linear_combination -h.nine/4
  have hm : 162*a^3+324*a^2+243*a+4*z^2+36 = 0 := by
    linear_combination 4*hq-11*a*hp
  have hr : 162*a^5+486*a^4+621*a^3+393*a^2+117*a+11 = 0 := by
    linear_combination ((12*a^2+12*a+4)*hq-(33*a^3+33*a^2+11*a+1)*hp)/3
  have hj := h.value
  rw [mul_pow a z,show z^2 = -(162*a^3+324*a^2+243*a+36)/4 by linear_combination hm/4] at hj
  have he : j = -(54*a^4+162*a^3+207*a^2+109*a+17) := by
    linear_combination (2*hj+(-4374*a^5-8748*a^4-6561*a^3-972*a^2+126)*hr)/90
  rw [he]
  exact five hr

theorem Normal.root (h : Normal x z d j) : spectrum j = 0 := by
  rw [spectrum_eq]
  by_cases hz : z = 0
  · subst z
    exact mul_eq_zero_of_left (even h) _
  rw [show x = x/z*z from (div_mul_cancel₀ x hz).symm] at h
  exact mul_eq_zero_of_right _ (odd h hz)

open TwoForty.First GD

theorem eight (hp : Params f x y z d) (hg : Jet 4 3 10 f g) (hd : g.natDegree ≤ 6) :
    4*d*g.coeff 4-3*(x^3+6*x*y+z)*g.coeff 5-10*(3*x^2+3*y)*g.coeff 6 = 0 := by
  have he := hg.recurrence 8 (by decide)
  have hf (i : ℕ) (hi : 4 < i) : f.coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (hp.short.trans_lt hi)
  have ht (i : ℕ) (hi : 6 < i) : g.coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  norm_num [Finset.sum_range_succ,hf,ht,hp.two,hp.three,hp.four] at he
  linear_combination -he

variable [IsAlgClosed K]

theorem normalize (h : Rows g x y z d)
    (he : 4*d*g.coeff 4-3*(x^3+6*x*y+z)*g.coeff 5-10*(3*x^2+3*y)*g.coeff 6 = 0) :
    ∃ j : K, spectrum j = 0 ∧ 5*y^5*j = -4*d*g.coeff 6 := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < 2)
  have hn : w ≠ 0 := fun hh => h.second_ne (by rw [← hw,hh]; ring)
  obtain ⟨X,hx⟩ := (show w ∣ x from ⟨_,(mul_div_cancel₀ x hn).symm⟩)
  obtain ⟨Z,hz⟩ := (show w^3 ∣ z from ⟨_,(mul_div_cancel₀ z (pow_ne_zero 3 hn)).symm⟩)
  obtain ⟨D,hd⟩ := (show w^4 ∣ d from ⟨_,(mul_div_cancel₀ d (pow_ne_zero 4 hn)).symm⟩)
  let j := -8*D*(6*D-9*X^2-6+Z^2)/45
  have h₇ := h.seven
  have h₉ := h.nine
  rw [h.four,h.five,h.six] at he
  rw [h.five,h.six] at h₉
  rw [← hw,hx,hz,hd] at he h₇ h₉
  refine ⟨j,Normal.root (x := X) (z := Z) (d := D) ⟨?_,?_,?_,?_⟩,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 7 hn)
    linear_combination h₇
  · apply mul_left_cancel₀ (pow_ne_zero 8 hn)
    linear_combination 3*he
  · apply mul_left_cancel₀ (pow_ne_zero 9 hn)
    linear_combination 3*h₉
  · unfold j
    ring
  rw [h.six,← hw,hx,hz,hd]
  unfold j
  ring

end J2.ThreeEightyFour.Half
