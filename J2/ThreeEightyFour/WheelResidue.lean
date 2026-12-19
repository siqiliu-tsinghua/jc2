module

public import J2.Residue.FirstVariation

/-! # The terminal quotient has a nonzero residue at infinity -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Wheel
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] {a b c u J z : K}
    {A B R S : K[X]}

omit [CharZero K] in
theorem shape (hd : A.natDegree = 9)
    (hs : ∀ i ≤ 9, ¬ 4 ∣ 9-i → A.coeff i = 0) :
    A = C (A.coeff 9)*X^9+C (A.coeff 5)*X^5+C (A.coeff 1)*X^1 := by
  ext i
  by_cases hi : i ≤ 9
  · interval_cases i <;> norm_num [coeff_C_mul,coeff_X_pow,coeff_X] <;>
      exact hs _ (by decide) (by decide)
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,ite_eq_right (show i ≠ 9 by omega),
    ite_eq_right (show i ≠ 5 by omega),ite_eq_right (show i ≠ 1 by omega),mul_zero,add_zero]

omit [CharZero K] in
theorem division (ha : A.natDegree = 9) (hb : B.natDegree = 12)
    (he : A = C a*X^9+C b*X^5+C c*X^1) (h : NoResidue A B) :
    a*B.coeff 8 = b*B.coeff 12 := by
  obtain ⟨T,ht,L,hL⟩ := h
  have ha' : A ≠ 0 := by rintro rfl;simp at ha
  have hd : L.natDegree ≤ 3 := by
    by_cases hl : L = 0
    · simp [hl]
    have hh := natDegree_sub_le B T
    rw [hL,natDegree_mul ha' hl] at hh
    omega
  rw [he,add_mul,add_mul,mul_assoc,mul_assoc (C b),mul_assoc (C c)] at hL
  have h₁ := congrArg (fun p : K[X] => p.coeff 8) hL
  have h₂ := congrArg (fun p : K[X] => p.coeff 12) hL
  simp only [coeff_sub,coeff_add,coeff_C_mul] at h₁ h₂
  norm_num [coeff_X_pow_mul',coeff_eq_zero_of_natDegree_lt (by omega : T.natDegree < 8),
    coeff_eq_zero_of_natDegree_lt (by omega : T.natDegree < 12),
    coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < 7),
    coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < 11),
    coeff_X_mul] at h₁ h₂
  linear_combination a*h₁-b*h₂

theorem nonzero (ha : A.natDegree = 9) (hb : B.natDegree = 12)
    (hs : ∀ i ≤ 9, ¬ 4 ∣ 9-i → A.coeff i = 0)
    (hj : 9*A*derivative B-12*derivative A*B = C J) (hn : J ≠ 0) :
    ¬ NoResidue A B := by
  intro h
  have he := shape ha hs
  have hl := division ha hb he h
  let r := A.coeff 9
  let s := A.coeff 5
  let t := A.coeff 1
  have hr : r ≠ 0 := by
    unfold r
    rw [← ha,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr fun e => by simp [e] at ha
  have hu : B.coeff 12 ≠ 0 := by
    rw [← hb,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr fun e => by simp [e] at hb
  have he' : A = C r*X^9+C s*X^5+C t*X^1 := he
  have ht : C (9*r)*(X^9*derivative B)-C (108*r)*(X^8*B)+
      (C (9*s)*(X^5*derivative B)-C (60*s)*(X^4*B))+
      (C (9*t)*(X^1*derivative B)-C (12*t)*B) = C J := by
    rw [he'] at hj
    norm_num [derivative_mul,derivative_X_pow,map_ofNat] at hj ⊢
    linear_combination hj
  have h₀ := congrArg (fun p : K[X] => p.coeff 0) ht
  have h₈ := congrArg (fun p : K[X] => p.coeff 8) ht
  have h₁ := congrArg (fun p : K[X] => p.coeff 16) ht
  simp only [coeff_add,coeff_sub,coeff_C_mul] at h₀ h₈ h₁
  norm_num [coeff_X_pow_mul',coeff_derivative,coeff_C,coeff_X_mul,
    coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < 16)] at h₀ h₈ h₁
  change r*B.coeff 8 = s*B.coeff 12 at hl
  have hz : s = 0 := by
    apply mul_right_cancel₀ hu
    linear_combination (h₁+36*hl)/12
  have hz' : B.coeff 8 = 0 := by apply mul_left_cancel₀ hr;rw [hl,hz,zero_mul,mul_zero]
  rw [hz,hz'] at h₈
  have hzero : B.coeff 0 = 0 := by
    apply mul_left_cancel₀ hr
    linear_combination -h₈/108
  apply hn
  rw [hzero] at h₀
  linear_combination -h₀

theorem contradiction (ha : A.natDegree = 9) (hb : B.natDegree = 12)
    (hs : ∀ i ≤ 9, ¬ 4 ∣ 9-i → A.coeff i = 0)
    (hj : 9*A*derivative B-12*derivative A*B = C J) (hn : J ≠ 0)
    (hc : c ≠ 0)
    (hR : 12*C z*R = C c*(17*X*derivative A-9*A))
    (hS : 12*C z*S = C c*(17*X*derivative B-12*B))
    (hm : NoResidue (A^2) (A*(C z*S+C c*B)-R*(C z*B))) : False := by
  have hd : 2 ≤ A.natDegree := by omega
  have hx := ((NoResidue.differential hd (X*B)).scale (17*c)).sub (hm.scale 12)
  have he : NoResidue (A^2) (C (8*c)*(A*B)) := by
    convert hx using 1
    rw [derivative_mul,derivative_X,map_mul,map_mul]
    norm_num [map_ofNat]
    linear_combination A*hS-B*hR
  exact nonzero ha hb hs hj hn ((he.unscale (mul_ne_zero (by norm_num) hc)).cancel hd)

end J2.ThreeEightyFour.Wheel
