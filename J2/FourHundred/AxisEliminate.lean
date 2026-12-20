module

public import J2.FourHundred.AxisInverse

/-! # Eliminating the two linear remainders -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.Axis
open Polynomial GD

variable {K : Type*} [Field K] {s : Law K} {p q w v f g r t u : K[X]}
    {m n i j k : ℕ} {a b c d e : K}

set_option maxHeartbeats 2200000 in
theorem Series.flat [CharZero K] {D : Params K} (h : Series s p q w v f)
    (t : Fits D p) : D.l = 0 ∧ D.r = 0 := by
  obtain ⟨hr,hl|hm⟩ := h.constraints t
  · exact ⟨hl,hr⟩
  refine ⟨?_,hr⟩
  by_contra hn
  have h1 := Row1.checked t h.root
  have h2 := Row2.checked t (h.power 2)
  have h4 := Row4.checked t (h.power 4)
  have h5 := Row5.checked t (h.power 5)
  have hv := h.backwards t
  have q17 := h.late 1 (by decide)
  have q18 := h.late 2 (by decide)
  have q19 := h.late 3 (by decide)
  have q20 := h.late 4 (by decide)
  have q21 := h.late 5 (by decide)
  have q23 := h.late 7 (by decide)
  norm_num [cell,hv.c0,hv.c1,hv.c2,hv.c3,hv.c5,hv.s0,hv.s2] at q17 q18 q19 q20 q21 q23
  rw [h5.c17,h4.c14,h2.c8,h1.c5] at q17
  rw [h5.c18,h4.c15,h2.c9,h1.c6] at q18
  rw [h5.c19,h4.c16,h2.c10,h1.c7] at q19
  rw [h5.c20,h4.c17,h2.c11,h1.c8] at q20
  rw [h5.c21,h4.c18,h2.c12,h1.c9] at q21
  rw [h5.c23,h4.c20,h2.c14,h1.c11] at q23
  simp only [hm,hr] at q17 q18 q19 q20 q21 q23
  have hd : f.coeff 4 = -4*f.coeff 1*D.t/3 - 5*D.a*D.l^2/27 := by
    apply mul_left_cancel₀ hn
    linear_combination 3*q17
  rw [hd] at q19 q20 q21 q23
  have hc : f.coeff 3 = -5*D.t/3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination -9*q19
  rw [hc] at q18 q20 q21 q23
  have hf : f.coeff 6 = 4*f.coeff 1*D.l^3/81 - 5*D.b*D.l^3/81 + 5*D.t^2/9 := by
    linear_combination q18
  rw [hf] at q20 q21 q23
  have he : 12*f.coeff 1*D.a + 5*D.l = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hn)
    linear_combination 243*q20
  have hg : f.coeff 7 = -4*f.coeff 1*D.b*D.l^3/81 + 2*f.coeff 1*D.t^2/9 +
      5*D.a*D.l^2*D.t/81 := by
    linear_combination q21
  rw [hg] at q23
  have ha : f.coeff 1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hn)
    linear_combination 243*q23 + 2*D.b*D.l^3*he
  rw [ha] at he
  apply hn
  linear_combination he/5

end J2.FourHundred.Axis
