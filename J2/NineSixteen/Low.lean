module

public import J2.NineSixteen.Shape
public import J2.Coefficients.Shift

/-! # Three low coefficients from the original axis -/

@[expose] public section
noncomputable section
namespace J2.NineSixteen
open MvPolynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R S T : Plane K} {a b c d z J v w u β : K}
    {f g L F D A : Polynomial K} {i j k l n m e r s : ℕ}

open Twelve375 (Jet)

theorem constant_mul (P Q : Plane K) :
    slice (P*Q) 0 = slice P 0 * slice Q 0 := by simp [slice_mul]

theorem constant_pow (P : Plane K) (n : ℕ) :
    slice (P^n) 0 = slice P 0 ^ n := by
  induction n with
  | zero => simpa using slice_y_pow (K:=K) 0 0
  | succ n ih => rw [pow_succ,constant_mul,ih,pow_succ]

theorem constant_shift (P : Plane K) (f : Polynomial K) :
    f^2 ∣ slice (subst (x K) (moveY f) P) 0 - (slice P 0 - f*slice P 1) := by
  have hy : slice (moveY f) 0 = -f := by
    have hh : slice (y K) 0 = 0 := by simpa using slice_y_pow (K:=K) 1 0
    simp [moveY,slice_sub,hh,slice_along]
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,slice_add,slice_add,slice_add,mul_add,add_sub_add_comm,add_sub_add_comm]
    exact dvd_add hp hq
  | monomial d c =>
    rw [monomial_pair,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
      slice_scale,constant_mul,slice_x_pow,constant_pow,hy,slice_scale,slice_xy,
      slice_scale,slice_xy]
    rcases Nat.eq_zero_or_pos (d 1) with h|h
    · simp [h]
    by_cases hh : d 1 = 1
    · simp [hh]; ring_nf; simp
    simp only [ite_eq_right h.ne',ite_eq_right hh,mul_zero,sub_zero]
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_right
    simpa using pow_dvd_pow (-f) (by omega : 2 ≤ d 1)

def delta (t : Jet K) : Polynomial K :=
  Polynomial.C t.a*Polynomial.X^3 + Polynomial.C t.b*Polynomial.X^5 +
    Polynomial.C t.c*Polynomial.X^7 + Polynomial.C t.d*Polynomial.X^9 +
    Polynomial.C t.e*Polynomial.X^11

theorem undo (t : Jet K) (e : ℕ) (P : Plane K) :
    subst (x K) (moveY (delta t)) (out t e P) = project e P := by
  simp only [out,subst_subst,subst_x,move,map_add,map_mul,map_pow,subst_y,subst_C,
    moveY,delta,along_C,along_X,add_assoc,sub_add_cancel,subst_id]

structure Low (P : Plane K) (t : Jet K) : Prop where
  one : entry P 1 0 = 0
  three : entry P 3 0 = t.a*entry P 0 1
  five : entry P 5 0 = t.b*entry P 0 1 + t.a*entry P 2 1

theorem Side.low_rows (h : Side 9 P) (t : Jet K) : Low (out t 9 P) t := by
  have hd : Polynomial.X^3 ∣ delta t := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    interval_cases i <;> simp [delta,Polynomial.coeff_add]
  have hh := constant_shift (out t 9 P) (delta t)
  rw [undo] at hh
  have hk : Polynomial.X^6 ∣ slice (out t 9 P) 0 - delta t*slice (out t 9 P) 1 := by
    have hm : Polynomial.X^6 ∣ delta t^2 := by
      convert pow_dvd_pow_of_dvd hd 2 using 1
      rw [← pow_mul]
    exact (dvd_sub_right ((pow_dvd_pow Polynomial.X (by decide : 6 ≤ 9)).trans h.floor)).mp
      (hm.trans hh)
  have hv := Polynomial.X_pow_dvd_iff.mp hk
  have h₁ := hv 1 (by decide)
  have h₃ := hv 3 (by decide)
  have h₅ := hv 5 (by decide)
  simp only [delta,add_mul,mul_assoc,Polynomial.coeff_sub,Polynomial.coeff_add,
    Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',slice_coeff] at h₁ h₃ h₅
  norm_num at h₁ h₃ h₅
  exact ⟨h₁,sub_eq_zero.mp h₃,(sub_eq_zero.mp h₅).trans (add_comm _ _)⟩

end J2.NineSixteen
