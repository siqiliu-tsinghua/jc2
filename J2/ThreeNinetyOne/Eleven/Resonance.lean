module

public import J2.ThreeNinetyOne.Eleven.System

/-! # Weighted radial equations with a single resonant coefficient -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]}

def op (m i : ℕ) (f t : K[X]) :=
  GD.theta m 4 f t + 4*(i:K[X])*f*t

theorem op_shift (f t : K[X]) (j : ℕ) :
    op m i f (X^j*t) = X^j*(op m i f t-4*(j:K[X])*f*t) := by
  have he : GD.radial (X^j*t) = X^j*((j:K[X])*t+GD.radial t) := by
    cases j with
    | zero => simp
    | succ j =>
      rw [GD.radial,derivative_mul,derivative_pow,Nat.add_sub_cancel]
      simp only [GD.radial,derivative_X,Nat.cast_succ,map_add,map_one,C_eq_natCast,pow_succ]
      ring
  unfold op GD.theta
  rw [he]
  ring

theorem op_dvd [CharZero K] (h : X^n ∣ op m i f t)
    (hf : f.eval 0 ≠ 0) (hc : i < n → t.coeff i = 0) : X^n ∣ t := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨v,rfl⟩ := ih ((pow_dvd_pow _ (by omega)).trans h) (fun hl => hc (by omega))
    have hv : v.eval 0 = 0 := by
      by_cases he : i = n
      · subst i
        rw [← coeff_zero_eq_eval_zero,← coeff_X_pow_mul v n 0,zero_add]
        exact hc (by omega)
      rw [op_shift,pow_succ',mul_comm X (X^n),mul_dvd_mul_iff_left
        (pow_ne_zero n (X_ne_zero (R:=K))),X_dvd_iff,coeff_zero_eq_eval_zero] at h
      have hh : 4*((i:K)-n)*f.eval 0*v.eval 0 = 0 := by
        simp only [op,GD.theta,GD.radial,eval_sub,eval_add,eval_mul,eval_X,
          eval_natCast,eval_ofNat] at h
        linear_combination h
      exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num)
        (sub_ne_zero.mpr (by exact_mod_cast he))) hf)
    rw [pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero]))

theorem op_sub (m i : ℕ) (f t s : K[X]) :
    op m i f (t-s) = op m i f t-op m i f s := by
  rw [op,GD.theta_sub,op,op]
  ring

theorem resonant [CharZero K] (h : X^n ∣ op m i f t)
    (hf : f.eval 0 ≠ 0) (hs : s.eval 0 ≠ 0) (ht : X^n ∣ op m i f (X^i*s)) :
    ∃ d : K, X^n ∣ t-X^i*(C d*s) := by
  let d := t.coeff i/s.eval 0
  refine ⟨d,op_dvd (m:=m) (i:=i) ?_ hf ?_⟩
  · have he : op m i f (X^i*(C d*s)) = C d*op m i f (X^i*s) := by
      rw [mul_left_comm,op,GD.theta_scale,op]; ring
    rw [op_sub,he]
    exact dvd_sub h (dvd_mul_of_dvd_right ht _)
  intro _
  have hh := coeff_X_pow_mul (C d*s) i 0
  rw [zero_add] at hh
  rw [coeff_sub,hh,coeff_C_mul,coeff_zero_eq_eval_zero]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hs).symm

theorem op_square (f : K[X]) (i : ℕ) : op 8 i f (X^i*f^2) = 0 := by
  rw [op_shift]
  simp [op,GD.theta,GD.radial,derivative_pow,map_ofNat]
  ring

end J2.ThreeNinetyOne.Eleven
