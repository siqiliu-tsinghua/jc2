module

public import J2.FourFive.Even

/-! # Boundary values of the quartic and quintic leading forms -/

@[expose] public section
noncomputable section
namespace J2.FourFive
open Polynomial Light
variable {K : Type*} [Field K] {F : Form K} {G : Polynomial K} {j : K}
  {P Q : Plane K} {u : Polynomial K}

theorem slice₀_mul (P Q : Plane K) :
    slice (P*Q) 0 = slice P 0*slice Q 0 := by simp [slice_mul]

theorem slice₀_pow (u : Polynomial K) (n : ℕ) :
    slice (sqY u^n) 0 = u^n := by
  induction n with
  | zero => simp only [pow_zero]; simpa using slice_y_pow (K := K) 0 0
  | succ n ih =>
    rw [pow_succ,slice₀_mul,ih,pow_succ]
    simp [sqY,slice_add,slice_y_pow,slice_along]

theorem slice₀_sqY (u : Polynomial K) : slice (sqY u) 0 = u := by simpa using slice₀_pow u 1
theorem slice₀_y : slice (y K) 0 = 0 := by simpa using slice_y_pow (K := K) 1 0

theorem topP (h : Bound ordinary F.first 24) :
    F.u.coeff 7^4+F.p.coeff 2*F.u.coeff 7^2+F.q.coeff 3*F.u.coeff 7+F.r.coeff 4 = 0 := by
  have hv : (slice F.first 0).coeff 28 = 0 := by rw [slice_coeff];exact entry_zero h (by decide)
  simp only [Form.first,left,slice_add,slice₀_mul,slice₀_pow,slice₀_sqY,slice_along,slice₀_y,
    mul_zero,add_zero,slice_x_pow,ite_true] at hv
  have t := peak F.ud
  have x' := Peak.var (K := K)
  have ht := ((((t.pow 4).add (((x'.pow 12).mul (peak F.pd)).mul (t.pow 2))).add
    (((x'.pow 18).mul (peak F.qd)).mul t)).add ((x'.pow 24).mul (peak F.rd))).coeff
  simpa only [one_pow,one_mul] using ht.symm.trans hv

variable [CharZero K]

namespace Rows
variable (w : Rows F G j)
include w

theorem topQ (h : Bound ordinary F.second 30) :
    F.u.coeff 7^5+F.b.coeff 2*F.u.coeff 7^3+F.c.coeff 3*F.u.coeff 7^2+
      F.d.coeff 4*F.u.coeff 7+F.e.coeff 5 = 0 := by
  have hv : (slice F.second 0).coeff 35 = 0 := by rw [slice_coeff];exact entry_zero h (by decide)
  simp only [Form.second,right,slice_add,slice₀_mul,slice₀_pow,slice₀_sqY,slice_along,slice₀_y,
    mul_zero,add_zero,slice_x_pow,ite_true] at hv
  have t := peak F.ud
  have x' := Peak.var (K := K)
  have a := peak (derivative_eq_zero.mp w.da).le
  have t₁ := (t.pow 5).add ((((x'.pow 6).mul a).mul (t.pow 4)).up (by decide))
  have t₂ := t₁.add (((x'.pow 12).mul (peak F.bd)).mul (t.pow 3))
  have t₃ := t₂.add (((x'.pow 18).mul (peak F.cd)).mul (t.pow 2))
  have t₄ := t₃.add (((x'.pow 24).mul (peak F.dd)).mul t)
  have ht := (t₄.add ((x'.pow 30).mul (peak F.ed))).coeff
  simpa only [one_pow,one_mul,add_zero] using ht.symm.trans hv

theorem bTop : 4*F.b.coeff 2-5*F.p.coeff 2 = 0 := by
  have hz := coeff_eq_zero_of_natDegree_lt (show F.f.natDegree < 2 by
    rw [derivative_eq_zero.mp w.df];decide)
  simpa [Form.f] using hz

theorem cTop : 4*F.c.coeff 3-5*F.q.coeff 3 = 0 := by
  have hz := coeff_eq_zero_of_natDegree_lt (show F.g.natDegree < 3 by
    rw [derivative_eq_zero.mp w.dg];decide)
  have n := fun i => Peak.nat (K := K) i
  have a := peak (derivative_eq_zero.mp w.da).le
  have ht := ((((n 4).mul (peak F.cd)).sub ((((n 4).mul a).mul (peak F.pd)).up
    (by decide))).sub ((n 5).mul (peak F.qd))).coeff
  simpa using ht.symm.trans hz

theorem dTop : 32*F.d.coeff 4-40*F.r.coeff 4-5*F.p.coeff 2^2 = 0 := by
  have hz := coeff_eq_zero_of_natDegree_lt (show F.h.natDegree < 4 by
    rw [derivative_eq_zero.mp w.dh];decide)
  have n := fun i => Peak.nat (K := K) i
  have a := peak (derivative_eq_zero.mp w.da).le
  have f := peak (derivative_eq_zero.mp w.df).le
  have t := (((n 32).mul (peak F.dd)).sub ((((n 32).mul a).mul (peak F.qd)).up
    (by decide))).sub ((n 40).mul (peak F.rd))
  have ht := ((t.sub ((n 5).mul ((peak F.pd).pow 2))).sub
    ((((n 6).mul f).mul (peak F.pd)).up (by decide))).coeff
  simpa using ht.symm.trans hz

theorem eTop : 16*F.e.coeff 5-5*F.p.coeff 2*F.q.coeff 3 = 0 := by
  have hz := coeff_eq_zero_of_natDegree_lt (show F.k.natDegree < 5 by
    rw [derivative_eq_zero.mp w.dk];decide)
  have n := fun i => Peak.nat (K := K) i
  have a := peak (derivative_eq_zero.mp w.da).le
  have f := peak (derivative_eq_zero.mp w.df).le
  have g := peak (derivative_eq_zero.mp w.dg).le
  have t := (((n 16).mul (peak F.ed)).sub ((((n 16).mul a).mul (peak F.rd)).up
    (by decide))).sub (((n 5).mul (peak F.pd)).mul (peak F.qd))
  have ht := ((t.sub ((((n 3).mul f).mul (peak F.qd)).up (by decide))).sub
    ((((n 2).mul g).mul (peak F.pd)).up (by decide))).coeff
  simpa using ht.symm.trans hz

theorem angle (hp : Bound ordinary F.first 24) (hq : Bound ordinary F.second 30) :
    -8*F.u.coeff 7^5+5*F.p.coeff 2^2*F.u.coeff 7+10*F.p.coeff 2*F.q.coeff 3 = 0 := by
  linear_combination 32*w.topQ hq-40*F.u.coeff 7*topP hp-
    8*F.u.coeff 7^3*w.bTop-8*F.u.coeff 7^2*w.cTop-F.u.coeff 7*w.dTop-2*w.eTop

theorem uTop (hp : Bound ordinary F.first 24) (hq : Bound ordinary F.second 30) (hj : j ≠ 0) :
    F.u.coeff 7 ≠ 0 := by
  intro hz
  have ha := w.angle hp hq
  rw [hz] at ha
  have hq' : F.q.coeff 3 = 0 := by
    apply (mul_eq_zero.mp (show F.p.coeff 2*F.q.coeff 3 = 0 by
      linear_combination ha/10)).resolve_left (w.p_nonzero hj)
  have hk := w.topK
  rw [hq'] at hk
  exact hj (by linear_combination -hk/16)

end Rows
end J2.FourFive
