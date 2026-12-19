module

public import J2.ThreeEightyFour.TwelveJac
import J2.GD.Radical

/-! # A second order differential equation for the first factor -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {T B N D E S R : K[X]}


def ode (T D : K[X]) := 2*T*derivative (derivative D)+3*derivative T*derivative D

omit [IsAlgClosed K] in
theorem equation_ne (h : 3*equation T R = 2*C J) (hj : J ≠ 0) : R ≠ 0 := by
  rintro rfl
  simp [equation,hj] at h

omit [IsAlgClosed K] in
theorem equation_prime (h : 3*equation T (D*L) = 2*C J) (hj : J ≠ 0) :
    IsCoprime D (derivative D) := by
  have hi : C ((2*J)⁻¹)* (2*C J) = 1 := by
    rw [← map_ofNat (C : K →+* K[X]) 2,← map_mul,← map_mul,
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) hj),map_one]
  refine ⟨C ((2*J)⁻¹)*(21*derivative T*L-6*T*derivative L),-6*C ((2*J)⁻¹)*T*L,?_⟩
  rw [← hi,← h,equation,derivative_mul]
  ring

omit [IsAlgClosed K] in
theorem EvenPair.at_root (h : EvenPair P Q T B N D E J) (hj : J ≠ 0)
    (hz : D.eval z = 0) :
    B.eval z = 0 ∧ (lastFactor B D E).eval z ≠ 0 ∧
    T.eval z*(derivative (lastFactor B D E)).eval z =
      2*(derivative T).eval z*(lastFactor B D E).eval z := by
  obtain ⟨h₂,h₁,h₀⟩ := h.rows
  replace h₂ := congrArg (eval z) h₂
  replace h₁ := congrArg (eval z) h₁
  replace h₀ := congrArg (eval z) h₀
  simp only [equation,linearRow,constantRow,lastFactor,derivative_mul,eval_mul,
    eval_add,eval_sub,eval_pow,eval_ofNat,eval_C,hz,zero_mul,mul_zero,add_zero,zero_sub,
    sub_zero,eval_zero] at h₂ h₁ h₀
  have he : E.eval z ≠ 0 := by
    intro e
    simp [e,hj] at h₂
  have ht : T.eval z ≠ 0 := by
    intro e
    simp [e,hj] at h₂
  have hd : (derivative D).eval z ≠ 0 := by
    intro e
    simp [e,hj] at h₂
  have hl : T.eval z*(derivative E).eval z-2*(derivative T).eval z*E.eval z = 0 := by
    by_contra hn
    have hb : B.eval z = 0 := by simpa [he,hn] using h₀
    simp [he,hb,hn] at h₁
  have hb : B.eval z = 0 := by simpa [hl,he,ht,hd] using h₁
  refine ⟨hb,by simp [lastFactor,hz,he],?_⟩
  simp [lastFactor,derivative_mul,hz,hb]
  linear_combination 2*hl

omit [IsAlgClosed K] in
theorem ode_root (h : 3*equation T (D*L) = 2*C J) (hz : D.eval z = 0)
    (hn : L.eval z ≠ 0)
    (he : T.eval z*(derivative L).eval z = 2*(derivative T).eval z*L.eval z) :
    (ode T D).eval z = 0 := by
  have ht := congrArg (fun p => eval z (derivative p)) h
  simp [equation,derivative_mul,hz] at ht
  apply mul_left_cancel₀ hn
  simp only [ode,eval_add,eval_mul,eval_ofNat]
  linear_combination -ht - 4*(derivative D).eval z*he

theorem EvenPair.differential (h : EvenPair P Q T B N D E J) (hj : J ≠ 0) :
    D ∣ ode T D := by
  have hn := left_ne_zero_of_mul (equation_ne h.rows.1 hj)
  apply (equation_prime h.rows.1 hj).dvd_of_dvd_mul_left
  apply (GD.rad_log hn).trans
  apply mul_dvd_mul_left
  apply GD.rad_dvd hn
  intro z hz
  obtain ⟨_,hne,he⟩ := h.at_root hj (z := z) hz
  exact ode_root h.rows.1 hz hne he

end J2.ThreeEightyFour.Twelve
