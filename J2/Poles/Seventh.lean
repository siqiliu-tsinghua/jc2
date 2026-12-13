module

public import J2.Poles.SquareLaw
public import J2.GD.Positive.Normalize

/-! # The seventh-power law at a triple root of a two to three pair -/

@[expose] public section
noncomputable section
namespace J2.Poles.Square
open Polynomial OneFifty GD

variable {K : Type*} [Field K] [CharZero K] {u v L : K} {A B R : Polynomial K}

set_option maxHeartbeats 600000 in
theorem monic_seventh (h : Shape A B)
    (he : 2*A*derivative B-3*derivative A*B = C L)
    (hd : R.degree < 6) (hr : R.coeff 5 = v) (hv : A ∣ B-R) :
    196*v^7 = 3*L^2 := by
  obtain ⟨a,_,h₄,h₂,h₀,h₇,h₅,_,h₁⟩ := h.coefficients
  have e₀ := congrArg (fun p : Polynomial K => p.coeff 0) he
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₀
  norm_num [h.odd 0 (by decide) (by decide) (by decide) (by decide) (by decide)] at e₀
  have hL : L = 189*a^7/64 := by
    linear_combination -e₀ + B.coeff 1/2*h₀ + 3*a^3/64*h₁
  obtain ⟨T,hT⟩ := hv
  have hl := quotient_bound h.da (by decide) (n := 3) h.db hd hT
  have hT' (i : ℕ) (hi : 3 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hR' := (degree_lt_iff_coeff_zero R 6).mp hd
  have hA (i : ℕ) (hi : 6 < i) : A.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [h.da]; exact hi)
  have h₆ : A.coeff 6 = 1 := h.da ▸ h.ma.coeff_natDegree
  have h₉ : B.coeff 9 = 1 := h.db ▸ h.mb.coeff_natDegree
  have t₉ := congrArg (fun p : Polynomial K => p.coeff 9) hT
  have t₇ := congrArg (fun p : Polynomial K => p.coeff 7) hT
  have t₅ := congrArg (fun p : Polynomial K => p.coeff 5) hT
  simp only [coeff_sub,coeff_product,Finset.sum_range_succ] at t₉ t₇ t₅
  norm_num at t₉ t₇ t₅
  simp (disch := decide) only [hT',hR',h.even,hr,h₉,h₇,h₆,h₄,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero,one_mul] at t₉ t₇ t₅
  have he' : T.coeff 3 = 1 := by linear_combination -t₉
  rw [he'] at t₇ t₅
  have hu : T.coeff 1 = a := by linear_combination -t₇
  rw [hu] at t₅
  have hv' : v = 3*a^2/4 := by linear_combination -t₅ + 1/4*h₅ - 1/2*h₂
  rw [hv',hL]
  ring

theorem triple (hu : u ≠ 0) (ha : A.natDegree = 6) (hb : B.natDegree = 9)
    (hag : ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ 6 → A.coeff i = 0)
    (hbg : ∀ i, i ≠ 1 → i ≠ 3 → i ≠ 5 → i ≠ 7 → i ≠ 9 → B.coeff i = 0)
    (hA : A.coeff 6 = u^2) (hB : B.coeff 9 = u^3) (hn : L ≠ 0)
    (he : 2*A*derivative B-3*derivative A*B = C L)
    (hd : R.degree < 6) (hr : R.coeff 5 = v*A.coeff 6) (hv : A ∣ B-R) :
    196*v^7*u^3 = 3*L^2 := by
  have ha' : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; contradiction
  have hb' : B ≠ 0 := by intro h; rw [h,natDegree_zero] at hb; contradiction
  have hl : A.leadingCoeff = u^2 := by rw [← coeff_natDegree,ha,hA]
  have hm : B.leadingCoeff = u^3 := by rw [← coeff_natDegree,hb,hB]
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  have h₁ : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr ha')
  have h₂ : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hb')
  have hj : 2*unitLeading A*derivative (unitLeading B) -
      3*derivative (unitLeading A)*unitLeading B = C (L*a*b) := by
    change 2*(A*C a)*derivative (B*C b)-3*derivative (A*C a)*(B*C b) = _
    rw [derivative_mul,derivative_mul,derivative_C,derivative_C,map_mul,map_mul]
    linear_combination C a*C b*he
  have h : Shape (unitLeading A) (unitLeading B) := by
    refine ⟨unit_monic ha',unit_monic hb',(unit_degree ha').trans ha,
      (unit_degree hb').trans hb,?_,?_,_,mul_ne_zero (mul_ne_zero hn h₁) h₂,hj⟩
    · intro i h₀ h₂ h₄ h₆
      rw [unitLeading,coeff_mul_C,hag i h₀ h₂ h₄ h₆,zero_mul]
    · intro i h₁ h₃ h₅ h₇ h₉
      rw [unitLeading,coeff_mul_C,hbg i h₁ h₃ h₅ h₇ h₉,zero_mul]
  have hd' : (R*C b).degree < 6 := by rw [degree_mul_C h₂]; exact hd
  have hr' : (R*C b).coeff 5 = v*u^2*b := by rw [coeff_mul_C,hr,hA]
  have hv' : unitLeading A ∣ unitLeading B - R*C b := by
    obtain ⟨T,hT⟩ := hv
    refine ⟨C a⁻¹*T*C b,?_⟩
    have hz : C a*C a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ h₁,map_one]
    change B*C b-R*C b = A*C a*(C a⁻¹*T*C b)
    linear_combination C b*hT - A*T*C b*hz
  have hw := monic_seventh h hj hd' hr' hv'
  unfold a b at hw
  rw [hl,hm] at hw
  field_simp at hw
  exact hw

end J2.Poles.Square
