module

public import J2.OneFifty.Terminal

/-! # The first switched residue of a two-step triple comes from the seventh power -/

@[expose] public section
noncomputable section
namespace J2.Twelve
open Polynomial Residue

open OneFifty GD

variable {K : Type*} [Field K] {A B R : K[X]} {J : K}

def remainder (a : K) :=
  C (4478976*a^21)*X^0+C (11507265*a^20)*X^2+C (13247388*a^19)*X^4+
  C (7634088*a^18)*X^6+C (2309472*a^17)*X^8

set_option maxHeartbeats 800000 in
theorem division (a : K) : nine (C a) ∣ 2048*six (C a)^7-remainder a := by
  let p := C a
  refine ⟨1476225*p^16*X^1 + 14425128*p^15*X^3 + 83252016*p^14*X^5 +
    326514240*p^13*X^7 + 925272480*p^12*X^9 + 1977169024*p^11*X^11 +
    3285714176*p^10*X^13 + 4340356096*p^9*X^15 + 4622785536*p^8*X^17 +
    3999326208*p^7*X^19 + 2813657088*p^6*X^21 + 1600389120*p^5*X^23 +
    725581824*p^4*X^25 + 255197184*p^3*X^27 + 66322432*p^2*X^29 +
    11534336*p^1*X^31 + 1048576*X^33,?_⟩
  simp only [p,remainder,six,nine,map_mul,map_pow,map_ofNat]
  ring

variable [CharZero K]

theorem seventh (h : Shape A B) (hd : B ∣ A^7-R)
    (hr : ∀ j, 8 ≤ j → R.coeff j = 0) : False := by
  obtain ⟨a,hn,h₄,h₃₂⟩ := h.scaled
  have hd' := division a
  rw [← h₄,← h₃₂,mul_pow] at hd'
  have ht : B ∣ remainder a - 33554432*R := by
    have hv := dvd_sub (hd.mul_left 33554432) ((dvd_mul_left B 32).trans hd')
    convert hv using 1
    ring
  have hh : (remainder a - 33554432*R).natDegree ≤ 8 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_sub,coeff_ofNat_mul,hr j hj.le,mul_zero,sub_zero]
    simp only [remainder,coeff_add,coeff_C_mul_X_pow]
    split_ifs <;> first | omega | ring
  have he : remainder a - 33554432*R = 0 := by
    by_contra hne
    have := natDegree_le_of_dvd ht hne
    rw [h.db] at this
    omega
  have hv := congrArg (fun p : Polynomial K => p.coeff 8) he
  simp only [coeff_sub,coeff_ofNat_mul,hr 8 le_rfl,coeff_zero,remainder,
    coeff_add,coeff_C_mul_X_pow] at hv
  norm_num [hn] at hv

theorem normalized (ha : A.natDegree = 6) (hb : B.natDegree = 9)
    (he : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ 6 → A.coeff i = 0)
    (ho : ∀ i, i ≠ 1 → i ≠ 3 → i ≠ 5 → i ≠ 7 → i ≠ 9 → B.coeff i = 0)
    (hj : 2*A*derivative B-3*derivative A*B = C J) (hn : J ≠ 0)
    (hr : ∀ j, 8 ≤ j → R.coeff j = 0) (hd : B ∣ A^7-R) : False := by
  have hb' : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; contradiction
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  have h₁ : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hb')
  refine seventh (shape_of_pair ha hb he ho hj hn) (R := R*C (a^7)) ?_ ?_
  · obtain ⟨T,hT⟩ := hd
    have hu : C b*C b⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ h₁,map_one]
    refine ⟨C b⁻¹*T*C (a^7),?_⟩
    change (A*C a)^7-R*C (a^7) = B*C b*(C b⁻¹*T*C (a^7))
    rw [mul_pow,← map_pow C a]
    linear_combination C (a^7)*hT - B*T*C (a^7)*hu
  intro j hj
  rw [coeff_mul_C,hr _ hj,zero_mul]

end J2.Twelve
