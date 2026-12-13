module

public import J2.Trace.Matrix

/-! # The trace identity on every scalar fiber -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Trace.Base

variable {K : Type*} [Field K] (d : Base K) {Q : Plane K} {J : K}
  {i n E : ℕ} {F : ℤ}

def fiber (c : K) : Base K :=
  ⟨d.P-C c,d.m,d.pos,by
    rw [sub_eq_add_neg,← map_neg]
    exact d.monic.add (bound_C _ _) (Nat.cast_pos.mpr d.pos)⟩

theorem trace_derivative (h : jac d.P Q = C J) (c : K) (j : ℕ) :
    Polynomial.derivative (((d.fiber c).matrix Q)^j).trace =
      -((j:Polynomial K)*Polynomial.C J)*(d.fiber c).res (Q^(j-1)) := by
  have he : jac (d.fiber c).P Q = C J := by
    change jac (d.P-C c) Q = C J
    rw [jac_sub_left,jac_C_left,sub_zero,h]
  rw [trace_power,constant_jac _ he,neg_mul]

def localFiber (E : ℕ) (c : K) : Base K :=
  ⟨d.P-C c*x K^E,d.m,d.pos,by
    rw [sub_eq_add_neg,← neg_mul,← map_neg]
    have hl := ((bound_x K (axis 1)).pow E).C_mul (-c)
    exact d.monic.add hl (by simp [axis,d.pos])⟩

theorem radial_fiber (E : ℕ) (c : K) :
    radial E (d.localFiber E c).P = radial E d.P := by
  change radial E (d.P-C c*x K^E) = radial E d.P
  have h : radial E (C c*x K^E) = 0 := by
    rw [radial,pderiv_C_mul]
    cases E with
    | zero => simp
    | succ e =>
      rw [pderiv_pow,show pderiv 0 (x K) = 1 from pderiv_X_self _,pow_succ,Nat.add_sub_cancel]
      push_cast
      ring
  rw [radial,map_sub,radial]
  unfold radial at h
  linear_combination -h

theorem local_fiber (h : localJac E F d.P Q = C J*x K^n) (c : K) :
    localJac E F (d.localFiber E c).P Q = C J*x K^n := by
  rw [← h,localJac,localJac,d.radial_fiber]
  have h₁ : pderiv 1 (d.localFiber E c).P = pderiv 1 d.P := by
    change pderiv 1 (d.P-C c*x K^E) = _
    rw [map_sub,pderiv_C_mul,pderiv_pow,show pderiv 1 (x K) = 0 from
      pderiv_X_of_ne (by decide),mul_zero,mul_zero,sub_zero]
  rw [h₁]

theorem local_trace_power (h : localJac E F d.P Q = C J*x K^n) (c : K) (j : ℕ) :
    eulerOp (j*F) 1 (((d.localFiber E c).matrix Q)^j).trace =
      -((j:Polynomial K)*Polynomial.C J)*(Polynomial.X^n*(d.localFiber E c).res (Q^(j-1))) := by
  rw [trace_power,source _ (d.local_fiber h c)]

theorem no_resonance_row [CharZero K] (h : localJac E F d.P Q = C J*x K^n) (hn : J ≠ 0)
    (c : K) (he : ((i:ℤ)+1)*F = (E:ℤ)+n) :
    ((d.localFiber E c).res (Q^i)).coeff E = 0 := by
  have h₁ := (d.localFiber E c).resonance (i := E) (j := i+1) (d.local_fiber h c) hn (Nat.succ_pos i)
    (by push_cast; exact he)
  rwa [Nat.add_sub_cancel] at h₁

end J2.Trace.Base
