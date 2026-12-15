module

public import J2.TwoHundred.Scalars
public import J2.GD.Positive.Normalize

/-! # The monic angular polynomials of the fourfold central block -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred
open Polynomial GD Residue

variable {K : Type*} [Field K] {A B : Polynomial K} {P Q : Plane K}

structure Angle (A B : Polynomial K) : Prop where
  ma : A.Monic
  mb : B.Monic
  da : A.natDegree = 12
  db : B.natDegree = 16
  first : ∀ i, (i > 12 ∨ ¬ 3 ∣ 12-i) → A.coeff i = 0
  second : ∀ i, (i > 16 ∨ ¬ 3 ∣ 16-i) → B.coeff i = 0
  eqn : ∃ L : K, L ≠ 0 ∧ 3*(A*derivative B)-4*(derivative A*B) = C L

theorem Angle.topA (h : Angle A B) : A.coeff 12 = 1 :=
  h.da ▸ h.ma.coeff_natDegree

theorem Angle.topB (h : Angle A B) : B.coeff 16 = 1 :=
  h.db ▸ h.mb.coeff_natDegree

variable [CharZero K]

theorem angle_of_tie {D c i : ℕ} (h : Chart P Q 3 4 D c 4) (t : Tie P Q 3 4 4 i 3)
    (hd : 3*D = i*4+2) (heq : 3*((3+4)*D-c)+i = i*(3*4+4*4)) :
    Angle (unitLeading (initialCol P i 3 12)) (unitLeading (initialCol Q i 3 16)) := by
  let A := initialCol P i 3 12
  let B := initialCol Q i 3 16
  have ha : A.natDegree = 12 := h.first.column_degree t.ap t.bp t.first
  have hb : B.natDegree = 16 := h.second.column_degree t.ap t.bp t.second
  have ha' : A ≠ 0 := by rintro he; rw [he,natDegree_zero] at ha; contradiction
  have hb' : B ≠ 0 := by rintro he; rw [he,natDegree_zero] at hb; contradiction
  refine ⟨unit_monic ha',unit_monic hb',(unit_degree ha').trans ha,
    (unit_degree hb').trans hb,?_,?_,?_⟩
  · intro i hi
    rw [unitLeading,coeff_mul_C]
    by_cases he : 12 < i
    · rw [coeff_eq_zero_of_natDegree_lt (ha.trans_lt he),zero_mul]
    rw [t.first.initial_gap t.coprime (by omega) (by omega),zero_mul]
  · intro i hi
    rw [unitLeading,coeff_mul_C]
    by_cases he : 16 < i
    · rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt he),zero_mul]
    rw [t.second.initial_gap t.coprime (by omega) (by omega),zero_mul]
  obtain ⟨J,hj,he⟩ := h.equation
  have hh : 3*A*derivative B-4*derivative A*B = C ((3:K)*J/2) := by
    simpa using t.end_eqn (D := D) he (d := 2) hd (by decide) heq
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  have hn : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr ha')
  have hm : b ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hb')
  refine ⟨3*J/2*a*b,by simp [hn,hm,hj],?_⟩
  change 3*(A*C a*derivative (B*C b))-4*(derivative (A*C a)*(B*C b)) = _
  rw [derivative_mul,derivative_mul,derivative_C,derivative_C,map_mul,map_mul]
  linear_combination C a*C b*hh

theorem angle (h : Chart P Q 3 4 2 5 4) (t : Tie P Q 3 4 4 1 3) :
    Angle (unitLeading (initialCol P 1 3 12)) (unitLeading (initialCol Q 1 3 16)) :=
  angle_of_tie h t rfl rfl

set_option maxHeartbeats 2200000 in
theorem Angle.scalars (h : Angle A B) :
    Scalars (A.coeff 9) (A.coeff 6) (A.coeff 3) (A.coeff 0)
      (B.coeff 13) (B.coeff 10) (B.coeff 7) (B.coeff 4) (B.coeff 1) := by
  obtain ⟨L,hn,he⟩ := h.eqn
  have atRow (i : ℕ) := congrArg (fun p : Polynomial K => p.coeff i) he
  have e₁ := atRow 24
  have e₂ := atRow 21
  have e₃ := atRow 18
  have e₄ := atRow 15
  have e₅ := atRow 12
  have e₆ := atRow 9
  have e₇ := atRow 6
  have e₈ := atRow 3
  have e₉ := atRow 0
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
  norm_num at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
  simp (disch := decide) only [h.first,h.second,h.topA,h.topB,mul_zero,zero_mul,add_zero,zero_add,
    sub_zero,one_mul,mul_one] at e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉
  constructor
  · linear_combination e₁/3
  · linear_combination e₂/3
  · linear_combination e₃/3
  · linear_combination e₄/3
  · linear_combination e₅/3
  · linear_combination e₆/3
  · linear_combination e₇/21
  · linear_combination e₈/3
  · intro hh
    exact hn (by linear_combination 3*hh - e₉)

end J2.TwoHundred
