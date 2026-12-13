module

public import J2.Quintic.High

/-! # Elimination of the odd rows of the shifted quintic -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Quintic

variable {K : Type*} [Field K] [CharZero K]
  {A H L q U V : Polynomial K} {J b : K} {n : ℕ}

theorem kernel (h : flow n U = 0) (m : K) (hm : m ≠ 0) :
    ∃ c : K, U = C (m*c)*X^n := by
  refine ⟨U.coeff n/m,?_⟩
  rw [mul_div_cancel₀ _ hm]
  apply polynomial_single
  intro i hi
  have he := congrArg (fun F : Polynomial K => F.coeff i) h
  simp only [flow_coeff,coeff_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hi.symm))

theorem cubic (he : 2*flow 21 U = 5*flow 6 H*X^15) :
    ∃ b : K, 2*U = 5*X^15*H+2*C b*X^21 := by
  have hh : flow 21 (2*U-5*X^15*H) = 0 := by
    simp only [flow,GD.radial,derivative_sub,derivative_mul,derivative_X_pow,
      derivative_ofNat] at he ⊢
    norm_num [map_ofNat] at he ⊢
    linear_combination he
  obtain ⟨b,hb⟩ := kernel hh 2 (by norm_num)
  rw [map_mul,map_ofNat] at hb
  exact ⟨b,by linear_combination hb⟩

set_option maxHeartbeats 800000 in
theorem linear (hb : 2*U = 5*X^15*H+2*C b*X^21)
    (he : 2*flow 27 V = 3*flow 6 H*U-C J*X^19) :
    ∃ t : K, 16*V = X^15*factor H J b t := by
  have hh : flow 27 (16*V-30*X^15*H^2-24*C b*X^21*H+C J*X^19) = 0 := by
    simp only [flow,GD.radial,derivative_sub,derivative_add,derivative_mul,derivative_pow,
      derivative_X,derivative_C,derivative_ofNat] at he ⊢
    norm_num [map_ofNat] at he ⊢
    linear_combination 8*he+12*(6*H-X*derivative H)*hb
  obtain ⟨t,ht⟩ := kernel hh 16 (by norm_num)
  rw [map_mul,map_ofNat] at ht
  exact ⟨t,by rw [factor]; linear_combination ht⟩

theorem contradiction (hj : J ≠ 0) (ha : A.natDegree ≤ 6) (hl : L.natDegree = 1)
    (hq : H = X^6*q-A^2) (hu : 2*flow 21 U = 5*flow 6 H*X^15)
    (hv : 2*flow 27 V = 3*flow 6 H*U-C J*X^19)
    (h₀ : flow 6 H * V = C J*X^19*(A^2-X^12*L)) : False := by
  obtain ⟨b,hb⟩ := cubic hu
  obtain ⟨t,ht⟩ := linear hb hv
  apply Balance.impossible (H := H) (A := A) (L := L) (q := q) (J := J) (b := b) (t := t)
  refine ⟨hj,ha,hl,hq,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 15 (X_ne_zero : (X:Polynomial K) ≠ 0))
  linear_combination 16*h₀-flow 6 H*ht

end J2.Quintic
