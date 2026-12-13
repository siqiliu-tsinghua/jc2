module

public import J2.OneFifty.Parameters

/-! # The terminal cube has nonzero residue -/

@[expose] public section
noncomputable section
namespace J2.OneFifty
open Polynomial

variable {K : Type*} [Field K] {A B R : Polynomial K}

def six (p : Polynomial K) :=
  4*X^6+8*p*X^4+10*p^2*X^2+3*p^3

def nine (p : Polynomial K) :=
  32*X^9+96*p*X^7+168*p^2*X^5+140*p^3*X^3+63*p^4*X

def remCube (a : K) :=
  C (-12474*a^13)*X^1 + C (-10773*a^12)*X^3 + C (-6804*a^11)*X^5

theorem cube_identity (a : K) :
    six (C a) ∣ (nine (C a))^3 - remCube a := by
  let p := C a
  refine ⟨4158*p^10*X + 73080*p^9*X^3 + 303240*p^8*X^5 + 690368*p^7*X^7 +
    1051904*p^6*X^9 + 1139712*p^5*X^11 + 904960*p^4*X^13 + 523264*p^3*X^15 +
    215040*p^2*X^17 + 57344*p*X^19 + 8192*X^21,?_⟩
  simp only [p,nine,six,remCube,map_mul,map_pow,map_neg,map_ofNat]
  ring

variable [CharZero K]

theorem Shape.scaled (h : Shape A B) :
    ∃ a : K, a ≠ 0 ∧ 4*A = six (C a) ∧ 32*B = nine (C a) := by
  obtain ⟨a,hn,h₄,h₂,h₀,h₇,h₅,h₃,h₁⟩ := h.coefficients
  refine ⟨a,hn,?_,?_⟩
  · have hu := A.as_sum_range_C_mul_X_pow
    have h₆ : A.coeff 6 = 1 := h.da ▸ h.ma.coeff_natDegree
    rw [h.da] at hu
    norm_num [Finset.sum_range_succ] at hu
    simp (disch := decide) only [h.even,h₄,h₆,map_one,map_zero,zero_mul,add_zero,
      one_mul,map_mul,map_ofNat] at hu
    have h₂' := congrArg C h₂
    have h₀' := congrArg C h₀
    simp only [map_mul,map_pow,map_ofNat] at h₂' h₀'
    unfold six
    linear_combination 4*hu + 2*X^2*h₂' + h₀'
  · have hv := B.as_sum_range_C_mul_X_pow
    have h₉ : B.coeff 9 = 1 := h.db ▸ h.mb.coeff_natDegree
    rw [h.db] at hv
    norm_num [Finset.sum_range_succ] at hv
    simp (disch := decide) only [h.odd,h₇,h₉,map_one,map_zero,zero_mul,add_zero,zero_add,
      one_mul,map_mul,map_ofNat] at hv
    have h₅' := congrArg C h₅
    have h₃' := congrArg C h₃
    have h₁' := congrArg C h₁
    simp only [map_mul,map_pow,map_ofNat] at h₅' h₃' h₁'
    unfold nine
    linear_combination 32*hv + 8*X^5*h₅' + 4*X^3*h₃' + X*h₁'

theorem Shape.nonzero (h : Shape A B) (hd : A ∣ B^3-R)
    (hr : ∀ j, 5 ≤ j → R.coeff j = 0) : False := by
  obtain ⟨a,hn,h₄,h₃₂⟩ := h.scaled
  have hd' := cube_identity a
  rw [← h₄,← h₃₂,mul_pow] at hd'
  have ht : A ∣ remCube a - 32768*R := by
    have hv := dvd_sub ((show A ∣ B^3-R from hd).mul_left 32768)
      ((dvd_mul_left A 4).trans hd')
    convert hv using 1
    ring
  have hh : (remCube a - 32768*R).natDegree ≤ 5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_sub,coeff_ofNat_mul,hr j hj.le,mul_zero,sub_zero]
    simp only [remCube,coeff_add,coeff_C_mul_X_pow]
    split_ifs <;> first | omega | ring
  have he : remCube a - 32768*R = 0 := by
    by_contra hn
    have := natDegree_le_of_dvd ht hn
    rw [h.da] at this
    omega
  have hv := congrArg (fun p : Polynomial K => p.coeff 5) he
  simp only [coeff_sub,coeff_ofNat_mul,hr 5 le_rfl,coeff_zero,remCube,
    coeff_add,coeff_C_mul_X_pow] at hv
  norm_num [hn] at hv

end J2.OneFifty
