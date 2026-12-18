module

public import J2.Orbit363.Read
public import J2.Small360.Shift

/-! # Monic terminal forms in the coordinate of the first moment -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {A B Z Y D S H T U V W F G R : K[X]}
    {J u v ν r ω θ a b c d e m n h k t l w : K}


private def scaled (u θ : K) (i : ℕ) (P : K[X]) : K[X] := C (u⁻¹^i)*P.comp (X+C (-θ))

theorem Polar.normalize (p : Polar Z Y θ J u) :
    ∃ A B : K[X], EndForm 2 3 5 1 A B 1 (J/u^5) ∧
      ∀ ⦃i : ℕ⦄ ⦃v : K⦄, Amplitude Z ((X+C θ)^i*Y) v → Amplitude A (X^i*B) (v/u) := by
  let A := scaled u θ 2 Z
  let B := scaled u θ 3 Y
  have hu := p.unit
  have h₁ : u⁻¹^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hu)
  have h₂ : u⁻¹^3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hu)
  refine ⟨A,B,⟨?_,?_,?_,?_,fun _ _ h => (h (one_dvd _)).elim,
    fun _ _ h => (h (one_dvd _)).elim,?_⟩,?_⟩
  · unfold A scaled
    rw [natDegree_C_mul h₁,natDegree_comp,natDegree_X_add_C,mul_one,p.form.da]
  · unfold B scaled
    rw [natDegree_C_mul h₂,natDegree_comp,natDegree_X_add_C,mul_one,p.form.db]
  · unfold A scaled
    rw [coeff_C_mul,Poles.Square.shift_top p.form.da.le,p.form.leadA,← mul_pow,
      inv_mul_cancel₀ hu]
  · unfold B scaled
    rw [coeff_C_mul,Poles.Square.shift_top p.form.db.le,p.form.leadB,← mul_pow,
      inv_mul_cancel₀ hu]
  · have he := congrArg (fun P => P.comp (X+C (-θ))) p.form.eqn
    unfold A B scaled
    rw [div_eq_mul_inv,← inv_pow]
    norm_num [derivative_comp,mul_comp,sub_comp,derivative_pow,-inv_pow] at he ⊢
    linear_combination (C u⁻¹)^5*he
  intro i v h
  have hs := Small360.amp_shift h (-θ)
  rw [mul_comp,pow_comp,add_comp,X_comp,C_comp,map_neg,add_assoc,neg_add_cancel,add_zero,← map_neg] at hs
  obtain ⟨R,hd,hr,hv⟩ := hs.scale (u⁻¹^3)
  refine ⟨R,?_,?_,?_⟩
  · unfold A scaled
    rwa [natDegree_C_mul h₁]
  · unfold A scaled
    rw [natDegree_C_mul h₁,hr,leadingCoeff_mul,leadingCoeff_C,div_eq_mul_inv]
    ring
  · unfold A B scaled
    rw [mul_left_comm]
    apply dvd_trans _ hv
    refine ⟨C (u⁻¹^2)⁻¹,?_⟩
    rw [mul_right_comm,← map_mul,mul_inv_cancel₀ h₁,map_one,one_mul]

end J2.Orbit363
