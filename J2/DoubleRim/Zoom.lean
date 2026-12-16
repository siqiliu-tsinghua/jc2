module

public import J2.DoubleRim.Comparison

/-! # Reading both terminal windows after arbitrary higher translations -/

@[expose] public section
noncomputable section
namespace J2.DoubleRim
open Polynomial

variable {K : Type*} [Field K] {P Q R S H T : Plane K}
    {a b c d e t l u v w z p q r J : K} {m n i j k : ℕ} {f g : K[X]}
open FourClusters (atCurve atCurve_x atCurve_y atCurve_C atCurve_border)
open GD (Agree)
open Residue

def window (k : ℕ) (z u : K) (P : Plane K) := zoom (4*k) (3*k) (tilt u (center z P))

theorem change (hf : Agree 2 f (tangent z u)) (hk : 0 < k) :
    ∃ g : K[X], g.eval 0 = 0 ∧ ∀ P, expand K (3*k) (atCurve f P) = atCurve g (window k z u P) := by
  obtain ⟨L,hL⟩ := hf
  refine ⟨X^(2*k)*expand K (3*k) L,by simp [hk.ne'],?_⟩
  intro P
  induction P using MvPolynomial.induction_on with
  | C a => simp [window,zoom,tilt,center]
  | add p q hp hq => simp only [window,zoom,tilt,center,map_add] at *;rw [hp,hq]
  | mul_X p i ih =>
    simp only [window,zoom,tilt,center,map_mul] at ih ⊢
    rw [ih]
    congr 1
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [show MvPolynomial.X 0 = x K from rfl];simp
    rw [show MvPolynomial.X 1 = y K from rfl,atCurve_y,sub_eq_iff_eq_add.mp hL,tangent]
    simp only [map_add,map_mul,map_pow,subst_y,subst_C,subst_x,shiftY,pow_one,expand_X,
      expand_C,atCurve_x,atCurve_y,atCurve_C,← pow_mul]
    rw [show 3*k*2 = 4*k+2*k by omega,pow_add]
    ring

theorem sample (hk : 0 < k)
    (hp : window k z u P = x K^(70*k)*R)
    (hq : window k z u Q = x K^(105*k)*S) :
    Sample P Q z u ((border S).eval 0) := by
  intro f hf
  obtain ⟨g,hg,he⟩ := change hf hk
  have h₃ : 0 < 3*k := by omega
  constructor
  · apply X_pow_dvd_iff.mpr
    intro i hi
    rw [← coeff_expand_mul' h₃,he,hp,map_mul (atCurve g),map_pow,atCurve_x]
    apply X_pow_dvd_iff.mp (dvd_mul_right _ _)
    have hh := Nat.mul_le_mul_left (3*k) (show i ≤ 23 by omega)
    omega
  apply Agree.of_coeff
  intro i hi
  rw [← coeff_expand_mul' h₃,he,hq,map_mul (atCurve g),map_pow,atCurve_x]
  by_cases hl : i < 35
  · rw [X_pow_dvd_iff.mp (dvd_mul_right (X^35) _) i hl]
    apply X_pow_dvd_iff.mp (dvd_mul_right _ _)
    have hh := Nat.mul_le_mul_left (3*k) (show i ≤ 34 by omega)
    omega
  obtain rfl : i = 35 := by omega
  rw [show 3*k*35 = 0+105*k by omega,coeff_X_pow_mul,show 35 = 0+35 from rfl,
    coeff_X_pow_mul,coeff_C_zero,coeff_zero_eq_eval_zero,atCurve_border,hg]

end J2.DoubleRim
