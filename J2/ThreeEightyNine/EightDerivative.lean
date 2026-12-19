module

public import J2.ThreeEightyNine.EightScale
public import J2.Eightfold.FirstRead

/-! # First jets of both Cauchy numerators at all three roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ} {F L W D : K[X]} {c z : K}

open scoped Classical
open ClockReduction Eightfold

namespace Three

theorem next_trace (g : Three P Q R T f J p n) (h : Mother f F L W c)
    (hz : z ∈ group f 8) (hD : F = (X-C z)*D) (hd : D.eval z ≠ 0)
    (hl : L.eval z ≠ 0) {r j : ℕ} (hr : r ≤ 2) (hj : j+1 = 3*r) :
    ∃ a : K, 15*a*(D^8*L).eval z = (derivative (D^8*L)).eval z ∧
      D.eval z ^ (1+3*r) * (derivative (numer T F r)).eval z =
        ((derivative (D^(1+3*r))).eval z-(2*(j:K)+5)*a*D.eval z^(1+3*r))*
          (numer T F r).eval z := by
  have he : D.eval z = (derivative F).eval z := by rw [hD];simp
  have ho (w : K) (hw : w ∈ group f 8) (hn : w ≠ z) : X-C w ∣ D := by
    have hv := h.root hw
    rw [hD,eval_mul,eval_sub,eval_X,eval_C] at hv
    exact dvd_iff_isRoot.mpr ((mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hn))
  have hf : f = (X-C z)^8*(D^8*L) := by rw [h.prod,hD,mul_pow,mul_assoc]
  have hu : (D^8*L).eval z ≠ 0 := by
    rw [eval_mul,eval_pow]
    exact mul_ne_zero (pow_ne_zero _ hd) hl
  have hh := g.toBoard.toFace
  have hc := hh.chart ((mem_group (by decide : 0 < 8)).mp hz) (by decide)
  have ht := tie hc
  have hform := ht.endForm hc .refl hh.first hh.second (hh.centered z) hf
    (d:=1) (by decide) (by decide) (by decide)
  have hJ : (3:K)*J/1 ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) g.jn) one_ne_zero
  have hv := g.local_value ((X-C z)^j*D^(1+3*r)) hr hz
    (fun w hw hn => dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (ho w hw hn) _) _)
  obtain ⟨a,ha,he'⟩ := local_read ht (hh.first.trans (congrArg (·^2) hf)) (hh.centered z)
    hform (by simpa using hJ) hu hv (by omega) (by omega)
  rw [hj,eval_pow] at he'
  have h₁ := g.trace h hz hr
  rw [← he] at h₁
  refine ⟨a,ha,?_⟩
  have h₂ : (derivative (numer T F r)).eval z =
      row T (3+r) ((X-C z)^j*D^(1+3*r)) := by
    rw [numer,hD,mul_pow,show (X-C z)^(1+3*r) = (X-C z)^2*(X-C z)^j by
      rw [← pow_add,show 1+3*r = 2+j by omega],mul_assoc,Moment.numerator_derivative]
  rw [h₂]
  exact trace_cross he' h₁ hform.da

theorem derivatives (g : Three P Q R T f J p n) (h : Mother f F L W c)
    (hz : z ∈ group f 8) :
    let v := numer T F 1
    let w := numer T F 2
    let a := (derivative F).eval z
    let b := (derivative (derivative F)).eval z
    let l := L.eval z
    let t := (derivative L).eval z
    5*a*l*(derivative v).eval z = -(2*b*l+3*a*t)*v.eval z ∧
      2*a*l*(derivative w).eval z = -(b*l+2*a*t)*w.eval z := by
  obtain ⟨D,hD,he,hd,hl,_⟩ := h.cut hz
  have hb : (derivative (derivative F)).eval z = 2*(derivative D).eval z := by
    rw [hD]
    simp
    ring
  obtain ⟨a,ha,hv⟩ := g.next_trace h hz hD hd hl (r:=1) (j:=2) (by decide) (by decide)
  obtain ⟨b,hb',hw⟩ := g.next_trace h hz hD hd hl (r:=2) (j:=5) (by decide) (by decide)
  norm_num [derivative_mul,derivative_pow,eval_mul,eval_pow] at ha hb' hv hw
  dsimp only
  rw [← he,hb]
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 7 hd)
    linear_combination 5*D.eval z^4*L.eval z*hv-3*(numer T F 1).eval z*ha
  apply mul_left_cancel₀ (pow_ne_zero 7 hd)
  linear_combination 2*D.eval z*L.eval z*hw-2*(numer T F 2).eval z*hb'

end Three

end J2.ThreeEightyNine.Eights
