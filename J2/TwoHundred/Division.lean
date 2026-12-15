module

public import J2.TwoHundred.Angle
public import J2.OneFifty.Terminal

/-! # The coefficient of degree fifteen in the remainder of A² modulo B -/

@[expose] public section
noncomputable section
namespace J2.TwoHundred
open Polynomial GD Residue

variable {K : Type*} [Field K] [CharZero K] {A B R : Polynomial K} {P Q : Plane K}

set_option maxHeartbeats 1500000 in
theorem Angle.division (h : Angle A B) (hd : B ∣ A^2-R)
    (hr : ∀ i, 15 ≤ i → R.coeff i = 0) : False := by
  obtain ⟨T,hT⟩ := hd
  have rt : R.natDegree ≤ 14 := natDegree_le_iff_coeff_eq_zero.mpr hr
  have ht : T.natDegree ≤ 8 := by
    by_cases hn : T = 0
    · simp [hn]
    have hh := natDegree_sub_le (A^2) R
    rw [hT,natDegree_mul h.mb.ne_zero hn,h.db,natDegree_pow,h.da] at hh
    omega
  have tt (i : ℕ) (hi : 8 < i) : T.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (ht.trans_lt hi)
  rw [sq] at hT
  have atRow (i : ℕ) := congrArg (fun p : Polynomial K => p.coeff i) hT
  have h₂₄ := atRow 24
  have h₂₁ := atRow 21
  have h₁₈ := atRow 18
  have h₁₅ := atRow 15
  simp only [coeff_sub,coeff_product,Finset.sum_range_succ] at h₂₄ h₂₁ h₁₈ h₁₅
  norm_num at h₂₄ h₂₁ h₁₈ h₁₅
  simp (disch := decide) only [hr,tt,h.first,h.second,h.topA,h.topB,mul_zero,zero_mul,add_zero,
    zero_add,sub_zero,one_mul,mul_one] at h₂₄ h₂₁ h₁₈ h₁₅
  have hu : T.coeff 8 = 1 := h₂₄.symm
  rw [hu] at h₂₁ h₁₈ h₁₅
  have hv : T.coeff 5 = 2*A.coeff 9-B.coeff 13 := by linear_combination -h₂₁
  rw [hv] at h₁₈ h₁₅
  have hw : T.coeff 2 = A.coeff 9^2 + 2*A.coeff 6-B.coeff 10-
      B.coeff 13*(2*A.coeff 9-B.coeff 13) := by linear_combination -h₁₈
  rw [hw] at h₁₅
  exact h.scalars.residue (by linear_combination h₁₅)

theorem Angle.raw_division (h : Angle (unitLeading A) (unitLeading B))
    (hn : B ≠ 0) (hd : B ∣ A^2-R) (hr : ∀ i, 15 ≤ i → R.coeff i = 0) : False := by
  let a := A.leadingCoeff⁻¹
  let b := B.leadingCoeff⁻¹
  apply h.division (R := R*C (a^2))
  · obtain ⟨T,hT⟩ := hd
    have hb := inv_ne_zero (leadingCoeff_ne_zero.mpr hn)
    have hu : C b*C b⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hb,map_one]
    refine ⟨C b⁻¹*T*C (a^2),?_⟩
    change (A*C a)^2-R*C (a^2) = B*C b*(C b⁻¹*T*C (a^2))
    rw [mul_pow,← map_pow C a]
    linear_combination C (a^2)*hT - B*T*C (a^2)*hu
  · intro i hi
    rw [coeff_mul_C,hr i hi,zero_mul]

theorem terminal_zero {D c i N : ℕ}
    (h : Chart P Q 3 4 D c 4) (t : Tie P Q 3 4 4 i 3)
    (hd : 3*D = i*4+2) (heq : 3*((3+4)*D-c)+i = i*(3*4+4*4))
    (hv : Vanishes Q (P^2) 16 N (3*i)) (hn : i*16+(i*(2*12)+1) ≤ 3*N) : False := by
  have hb : (initialCol Q i 3 16).natDegree = 16 := h.second.column_degree t.ap t.bp t.second
  obtain ⟨R,hr,he,hdiv⟩ := Value.power_leading hv (by decide) t.ap t.bp t.second t.first
    (by omega) hn hb
  refine (angle_of_tie h t hd heq).raw_division ?_ hdiv ?_
  · intro hz
    rw [hz,natDegree_zero] at hb
    contradiction
  intro i hi
  rcases eq_or_lt_of_le hi with rfl|hgt
  · exact he.trans (zero_mul _)
  exact coeff_eq_zero_of_degree_lt (hr.trans_le (by exact_mod_cast hgt))

theorem terminal_residue (h : Chart P Q 3 4 2 5 4) (t : Tie P Q 3 4 4 1 3)
    (hv : Vanishes Q (P^2) 16 160 3) : False :=
  terminal_zero h t rfl rfl hv (by decide)

end J2.TwoHundred
