module

public import J2.ThreeEightyFour.AtlasPrime

/-! # One polynomial for both first variations -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial TwoForty.Fifteen GD

variable {K : Type*} [Field K] {A B T D E F G N P : K[X]} {J L u a c : K} {p q n : ℕ}

def minor (A B D E : K[X]) : K[X] := 2*A*E-3*B*D

/-- The infinitesimal change prescribed by a single polynomial. -/
def variation (j : ℕ) (A P : K[X]) : K[X] :=
  4*P*derivative A-j*A*(P.divX+derivative P)

private theorem tilt (h : Spectrum A B T D E F G J u L a c) :
    theta 2 1 A (minor A B D E) = X*(2*C J*X*B-C (J*u)*A) := by
  rw [theta_eq,minor,map_sub]
  simp only [derivative_mul,derivative_ofNat]
  push_cast
  linear_combination 2*X*B*h.angle.eqn-X*A*h.one

variable [CharZero K]

theorem tilt_parameter (h : Spectrum A B T D E F G J u L a c)
    (da : A.natDegree = 2*q) (db : B.natDegree ≤ q+8) (hq : q = 6 ∨ q = 7)
    (hz : (minor A B D E).coeff (4*q) = 0) :
    ∃ P : K[X], P.natDegree ≤ 9-q ∧ minor A B D E = 4*C J*X*P := by
  let N := minor A B D E
  have hn : N.natDegree ≤ 10-q := by
    by_cases h₀ : N = 0
    · simp [h₀]
    have hd : N.natDegree ≠ 4*q := by
      intro he
      change N.coeff (4*q) = 0 at hz
      rw [← he,coeff_natDegree] at hz
      exact leadingCoeff_ne_zero.mpr h₀ hz
    have hθ := (theta_degree h.angle.na h₀
      (by omega : 2*A.natDegree ≠ 1*N.natDegree)).2
    have ht : (theta 2 1 A N).natDegree ≤ q+10 := by
      rw [show theta 2 1 A N = _ from tilt h]
      compute_degree; omega
    omega
  have hv : N.coeff 0 = 0 := by
    have za := h.angle.za
    have zd := h.angle.zb
    rw [coeff_zero_eq_eval_zero] at za zd
    simp [N,minor,coeff_zero_eq_eval_zero,za,zd]
  obtain ⟨M,hm⟩ := X_dvd_iff.mpr hv
  have dm : M.natDegree ≤ 9-q := by
    by_cases h₀ : M = 0
    · simp [h₀]
    rw [hm,natDegree_mul X_ne_zero h₀,natDegree_X] at hn
    omega
  have nj : 4*J ≠ 0 := mul_ne_zero (by norm_num) h.angle.ne
  refine ⟨C (4*J)⁻¹*M,(natDegree_C_mul_le ..).trans dm,?_⟩
  have hk : 4*C J*C (4*J)⁻¹ = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (C : K →+* K[X]) (mul_inv_cancel₀ nj)
  change N = _
  rw [hm]
  linear_combination -X*M*hk

theorem variation_eq (h : Spectrum A B T D E F G J u L a c)
    (hp : minor A B D E = 4*C J*X*P) :
    B = variation 2 A P ∧ E = variation 3 D P := by
  have ht := tilt h
  rw [hp,theta_eq,map_mul C J] at ht
  simp only [derivative_mul,derivative_ofNat,derivative_C,derivative_X] at ht
  push_cast at ht
  have hh : 2*X*B = 8*X*P*derivative A-4*A*(P+X*derivative P)+C u*A := by
    apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr h.angle.ne) (X_ne_zero (R := K)))
    linear_combination -ht
  have hu : u = 4*P.coeff 0 := by
    have he := congrArg (fun U => coeff U 1) hh
    simp only [coeff_add,coeff_sub,coeff_ofNat_mul,TwoRoots.coeff_one_mul,
      coeff_derivative,coeff_X,h.angle.za,h.value] at he
    norm_num at he
    apply mul_right_cancel₀ h.angle.first_ne
    linear_combination he
  have hb : B = variation 2 A P := by
    rw [hu,map_mul,map_ofNat] at hh
    unfold variation
    push_cast
    apply mul_left_cancel₀ (show 2*X ≠ (0:K[X]) from mul_ne_zero (by norm_num) X_ne_zero)
    linear_combination hh+4*A*X_mul_divX_add P
  refine ⟨hb,?_⟩
  rw [minor,hb,variation] at hp
  unfold variation
  push_cast at hp ⊢
  apply mul_left_cancel₀ (show 2*A ≠ (0:K[X]) from mul_ne_zero (by norm_num) h.angle.na)
  linear_combination hp-4*P*h.angle.eqn

end J2.ThreeEightyFour.Atlas
