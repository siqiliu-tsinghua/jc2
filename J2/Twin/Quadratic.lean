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

theorem Shape.quadratic_coeff [CharZero K] (h : Shape A B) (hd : A ∣ X^2*B-R)
    (hr : ∀ j, 6 ≤ j → R.coeff j = 0) {a : K}
    (h₄ : 4*A = six (C a)) (h₃₂ : 32*B = nine (C a)) :
    R.coeff 5 = -3*a^3/8 := by
  have hd' := quadratic_identity a
  rw [← h₄,← h₃₂] at hd'
  have ht : A ∣ remQuadratic a - 32*R := by
    have hv := dvd_sub (hd.mul_left 32) ((dvd_mul_left A 4).trans hd')
    convert hv using 1
    ring
  have hh : (remQuadratic a - 32*R).natDegree ≤ 5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_sub,coeff_ofNat_mul,hr j (by omega),mul_zero,sub_zero]
    simp only [remQuadratic,coeff_add,coeff_C_mul_X_pow]
    split_ifs <;> first | omega | ring
  have he : remQuadratic a - 32*R = 0 := by
    by_contra hn
    have := natDegree_le_of_dvd ht hn
    rw [h.da] at this
    omega
  have hv := congrArg (fun p : Polynomial K => p.coeff 5) he
  simp only [coeff_sub,coeff_ofNat_mul,coeff_zero,remQuadratic,
    coeff_add,coeff_C_mul_X_pow] at hv
  norm_num at hv
  linear_combination -hv/32

theorem Shape.quadratic [CharZero K] (h : Shape A B) (hd : A ∣ X^2*B-R)
    (hr : ∀ j, 5 ≤ j → R.coeff j = 0) : False := by
  obtain ⟨a,hn,h₄,h₃₂⟩ := h.scaled
  have hv := h.quadratic_coeff hd (fun j hj => hr j (by omega)) h₄ h₃₂
  rw [hr 5 le_rfl] at hv
  exact (show -3*a^3/8 ≠ 0 by norm_num [hn]) hv.symm

theorem Shape.quadratic_law [CharZero K] (h : Shape A B)
    (he : 2*A*derivative B-3*derivative A*B = C L)
    (hd : R.degree < 6) (hv : A ∣ X^2*B-R) : 24696*(R.coeff 5)^7 = -L^3 := by
  obtain ⟨a,_,h₄,h₃₂⟩ := h.scaled
  have ht : ((4:Polynomial K) * A).coeff 0 = 3*a^3 := by
    rw [h₄,coeff_zero_eq_eval_zero]
    simp [six]
  have ht' : ((32:Polynomial K) * B).coeff 1 = 63*a^4 := by
    rw [h₃₂]
    simp [nine,coeff_add,coeff_mul_X_pow',coeff_mul_X,coeff_zero_eq_eval_zero]
  rw [coeff_ofNat_mul] at ht ht'
  have e₀ := congrArg (fun p : Polynomial K => p.coeff 0) he
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ] at e₀
  norm_num [h.odd 0 (by decide) (by decide) (by decide) (by decide) (by decide)] at e₀
  have hL : L = 189*a^7/64 := by
    linear_combination -e₀ + B.coeff 1/2*ht + 3*a^3/64*ht'
  rw [h.quadratic_coeff hv ((degree_lt_iff_coeff_zero R 6).mp hd) h₄ h₃₂,hL]
  ring

end OneFifty

/-- The second moment retains the sign of the source, unlike the zeroth one. -/
theorem EndForm.quadratic_law [CharZero K] {v : K} (h : EndForm 2 3 3 2 A B u L)
    (hn : L ≠ 0) (hd : R.degree < 6) (hr : R.coeff 5 = v*A.coeff 6)
    (hv : A ∣ X^2*B-R) : 24696*v^7*u^8 = -L^3 := by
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
  have hl : A.leadingCoeff = u^2 := by rw [← coeff_natDegree,h.da,h.leadA]
  have hm : B.leadingCoeff = u^3 := by rw [← coeff_natDegree,h.db,h.leadB]
  have hu : u ≠ 0 := by
    intro hz
    have := h.da
    rw [hz,zero_pow (by decide)] at hl
    rw [leadingCoeff_eq_zero.mp hl,natDegree_zero] at this
    contradiction
  have h₁ : a ≠ 0 := by simp [a,hl,hu]
  have h₂ : b ≠ 0 := by simp [b,hm,hu]
  have hj : 2*unitLeading A*derivative (unitLeading B) -
      3*derivative (unitLeading A)*unitLeading B = C (L*a*b) := by
    change 2*(A*C a)*derivative (B*C b)-3*derivative (A*C a)*(B*C b) = _
    rw [derivative_mul,derivative_mul,derivative_C,derivative_C,map_mul,map_mul]
    have he : 2*A*derivative B-3*derivative A*B = C L := by simpa using h.eqn
    linear_combination C a*C b*he
  have hv' : unitLeading A ∣ X^2*unitLeading B-R*C b := by
    obtain ⟨T,hT⟩ := hv
    have hu : C a*C a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ h₁,map_one]
    refine ⟨C a⁻¹*T*C b,?_⟩
    change X^2*(B*C b)-R*C b = A*C a*(C a⁻¹*T*C b)
    linear_combination C b*hT - A*T*C b*hu
  have hw := hs.quadratic_law hj (by rw [degree_mul_C h₂]; exact hd) hv'
  rw [coeff_mul_C,hr,show A.coeff 6 = u^2 from h.leadA] at hw
  unfold a b at hw
  rw [hl,hm] at hw
  field_simp at hw
  exact hw

theorem EndForm.quadratic [CharZero K] (h : EndForm 2 3 3 2 A B u L)
    (hn : L ≠ 0) (hd : R.degree < 6) (hr : R.coeff 5 = 0) (hv : A ∣ X^2*B-R) : False := by
  have := h.quadratic_law hn hd (v := 0) (by rw [hr,zero_mul]) hv
  norm_num [hn] at this

end J2
