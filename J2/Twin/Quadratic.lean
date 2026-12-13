module

public import J2.OneFifty.Terminal
public import J2.Poles.Angle

/-! # A second nonvanishing coefficient of the triple terminal quotient -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial OneFifty GD

variable {K : Type*} [Field K] {A B R : Polynomial K} {u L : K}

namespace OneFifty

def remQuadratic (a : K) :=
  C (-18*a^5)*X^1 + C (-21*a^4)*X^3 + C (-12*a^3)*X^5

theorem quadratic_identity (a : K) :
    six (C a) ∣ X^2*nine (C a)-remQuadratic a := by
  refine ⟨6*(C a)^2*X + 8*C a*X^3 + 8*X^5,?_⟩
  simp only [nine,six,remQuadratic,map_mul,map_pow,map_neg,map_ofNat]
  ring

theorem Shape.quadratic [CharZero K] (h : Shape A B) (hd : A ∣ X^2*B-R)
    (hr : ∀ j, 5 ≤ j → R.coeff j = 0) : False := by
  obtain ⟨a,hn,h₄,h₃₂⟩ := h.scaled
  have hd' := quadratic_identity a
  rw [← h₄,← h₃₂] at hd'
  have ht : A ∣ remQuadratic a - 32*R := by
    have hv := dvd_sub (hd.mul_left 32) ((dvd_mul_left A 4).trans hd')
    convert hv using 1
    ring
  have hh : (remQuadratic a - 32*R).natDegree ≤ 5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_sub,coeff_ofNat_mul,hr j hj.le,mul_zero,sub_zero]
    simp only [remQuadratic,coeff_add,coeff_C_mul_X_pow]
    split_ifs <;> first | omega | ring
  have he : remQuadratic a - 32*R = 0 := by
    by_contra hn
    have := natDegree_le_of_dvd ht hn
    rw [h.da] at this
    omega
  have hv := congrArg (fun p : Polynomial K => p.coeff 5) he
  simp only [coeff_sub,coeff_ofNat_mul,hr 5 le_rfl,coeff_zero,remQuadratic,
    coeff_add,coeff_C_mul_X_pow] at hv
  norm_num [hn] at hv

end OneFifty

theorem EndForm.quadratic [CharZero K] (h : EndForm 2 3 3 2 A B u L)
    (hn : L ≠ 0) (hd : R.degree < 6) (hr : R.coeff 5 = 0) (hv : A ∣ X^2*B-R) : False := by
  have hs : Shape (unitLeading A) (unitLeading B) := by
    refine shape_of_pair (J := L) h.da h.db ?_ ?_ (by simpa using h.eqn) hn
    · intro j h₀ h₂ h₄ h₆
      rcases le_or_gt j (2*3) with hj|hj
      · exact h.first j hj (by omega)
      · exact coeff_eq_zero_of_natDegree_lt (h.da.trans_lt hj)
    · intro j h₁ h₃ h₅ h₇ h₉
      rcases le_or_gt j (3*3) with hj|hj
      · exact h.second j hj (by omega)
      · exact coeff_eq_zero_of_natDegree_lt (h.db.trans_lt hj)
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  apply hs.quadratic (R := R*C b)
  · have ha : A ≠ 0 := by
      intro hz
      have := h.da
      rw [hz,natDegree_zero] at this
      contradiction
    have h₁ : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr ha)
    obtain ⟨T,hT⟩ := hv
    have hu : C a*C a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ h₁,map_one]
    refine ⟨C a⁻¹*T*C b,?_⟩
    change X^2*(B*C b)-R*C b = A*C a*(C a⁻¹*T*C b)
    linear_combination C b*hT - A*T*C b*hu
  · intro j hj
    rw [coeff_mul_C]
    rcases hj.eq_or_lt with rfl|hl
    · rw [hr,zero_mul]
    rw [(degree_lt_iff_coeff_zero R 6).mp hd j hl,zero_mul]

end J2
