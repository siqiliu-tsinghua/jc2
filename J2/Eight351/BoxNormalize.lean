module

public import J2.Eight351.BoxLast
public import J2.Eight351.Dilate

/-! # Reducing the clock on the square to a depressed cubic -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial
open scoped Classical

namespace Box
open Eightfold.Mother

variable {K : Type*} [Field K] {R F M H S f : K[X]} {a b d c : K}
variable [CharZero K]

theorem depress (hf : F.Monic) (df : F.natDegree = 3) :
    ∃ t a b : K, F.comp (X+C t) = depressed a b := by
  let p := F.coeff 2
  let q := F.coeff 1
  let r := F.coeff 0
  have ht : F = X^3+C p*X^2+C q*X+C r := by
    have h₀ := hf.coeff_natDegree
    rw [df] at h₀
    conv_lhs => rw [F.as_sum_range_C_mul_X_pow]
    rw [df]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,h₀,p,q,r,map_one]
    ring
  let t := -p/3
  have he : 3*C t+C p = (0:K[X]) := by
    rw [← map_ofNat (C : K →+* K[X]),← map_mul,← map_add,show 3*t+p = 0 by unfold t; ring,map_zero]
  refine ⟨t,3*t^2+2*p*t+q,t^3+p*t^2+q*t+r,?_⟩
  rw [ht]
  simp only [depressed,add_comp,pow_comp,mul_comp,X_comp,C_comp,map_add,map_mul,map_ofNat,map_pow]
  linear_combination X^2*he

omit [CharZero K] in
theorem multiply (a b : K) (F M R : K[X]) :
    clockOp (C a*F) (C b*M) R = C (a*b)*clockOp F M R := by
  simp only [clockOp,derivative_mul,derivative_C,map_mul]
  ring

theorem no_clock (hf : H ≠ 0) (df : H.natDegree = 3)
    (hr : R.natDegree = 11) (hc : c ≠ 0)
    (he : clockOp H (C c*(H^2+C d)) R = 1) : False := by
  let l := H.leadingCoeff
  let F := GD.unitLeading H
  have hl : l ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hh : H = C l*F := by
    unfold F GD.unitLeading
    rw [mul_left_comm,← map_mul,mul_inv_cancel₀ hl,map_one,mul_one]
  let s := c*l^2
  let t := d/l^2
  have hs : s ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hl)
  have hM : C c*(H^2+C d) = C s*(F^2+C t) := by
    rw [hh,mul_pow,show s = _ from rfl,map_mul,mul_assoc,mul_add (C (l^2)),← map_mul,
      show l^2*t = d by exact mul_div_cancel₀ _ (pow_ne_zero _ hl),map_pow]
  rw [hM,hh,multiply] at he
  have hq : clockOp F (F^2+C t) R = C ((l*s)⁻¹) := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (mul_ne_zero hl hs))
    rw [he,← map_mul,mul_inv_cancel₀ (mul_ne_zero hl hs),map_one]
  obtain ⟨x,a,b,hx⟩ := depress (GD.unit_monic hf) ((GD.unit_degree hf).trans df)
  have h₀ := Cert.change_variable hq (Y := X+C x) (b := 1) (by simp)
  rw [add_comp,pow_comp,C_comp,mul_one,hx] at h₀
  exact no_op (by rw [natDegree_comp,hr,natDegree_X_add_C,mul_one])
    (inv_ne_zero (mul_ne_zero hl hs)) h₀

end Box

end J2.Eight351
