module

public import J2.Poles.IntegerRows

/-! # Cubic residue law for a quartic at an integral angle -/

@[expose] public section
noncomputable section
namespace J2.Poles.Square
open Polynomial Residue

variable {K : Type*} [Field K] {A B R : Polynomial K} {v L u : K}

theorem shift_top {n : ℕ} (h : A.natDegree ≤ n) (z : K) :
    (A.comp (X+C z)).coeff n = A.coeff n := by
  have hd : (A.comp (X+C z)).natDegree = A.natDegree := by
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
  rcases h.eq_or_lt with rfl|h
  · conv_lhs => arg 2; rw [← hd]
    rw [coeff_natDegree,coeff_natDegree,leadingCoeff_comp (by simp),
      (monic_X_add_C _).leadingCoeff,one_pow,mul_one]
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h),coeff_eq_zero_of_natDegree_lt h]

variable [CharZero K]

theorem shifted_rows (ha : A.natDegree = 4) (hb : B.natDegree = 6)
    (hA : A.coeff 4 = 1) (hB : B.coeff 6 = 1)
    (he : 2*A*derivative B-3*derivative A*B = C L)
    (hd : R.degree < 4) (hr : R.coeff 3 = v) (hv : A ∣ B-R) : 9*v^3 = -L := by
  let z := -A.coeff 3/4
  have hp : (A.comp (X+C z)).coeff 3 = 0 := by
    conv_lhs => arg 1; arg 1; rw [A.as_sum_range_C_mul_X_pow,ha]
    norm_num [Finset.sum_range_succ,add_comp,mul_comp,pow_comp,coeff_add,coeff_C_mul,
      coeff_X,coeff_X_add_C_pow,Nat.choose,hA,z]
  have hr' : R.natDegree ≤ 3 := by
    by_cases hz : R = 0
    · simp [hz]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr hd)
  refine integer_rows (B := B.comp (X+C z)) (R := R.comp (X+C z))
    (by rw [natDegree_comp,natDegree_X_add_C,mul_one,ha])
    (by rw [natDegree_comp,natDegree_X_add_C,mul_one,hb])
    ((shift_top ha.le _).trans hA) ((shift_top hb.le _).trans hB) hp ?_ ?_
    ((shift_top hr' _).trans hr) ?_
  · have hh := congrArg (fun p => p.comp (X+C z)) he
    norm_num [derivative_comp,mul_comp,sub_comp] at hh ⊢
    exact hh
  · rwa [degree_comp (by rw [degree_X_add_C]; exact zero_lt_one),degree_X_add_C,mul_one]
  obtain ⟨T,hT⟩ := hv
  exact ⟨T.comp (X+C z),by rw [← sub_comp,hT,mul_comp]⟩

/-- The same cubic law holds when the last angle admits all powers,
including translations of the quartic. -/
theorem integer_double (h : EndForm 2 3 2 1 A B u L) (hu : u ≠ 0)
    (hd : R.degree < 4) (hr : R.coeff 3 = v*A.coeff 4) (hv : A ∣ B-R) :
    9*v^3*u^2 = -L := by
  have ha : A.coeff 4 = u^2 := h.leadA
  have hb : B.coeff 6 = u^3 := h.leadB
  have he : 2*A*derivative B-3*derivative A*B = C L := by simpa using h.eqn
  let a := (u^2)⁻¹
  let b := (u^3)⁻¹
  have an : a ≠ 0 := inv_ne_zero (pow_ne_zero _ hu)
  have bn : b ≠ 0 := inv_ne_zero (pow_ne_zero _ hu)
  have hx : 9*(v/u)^3 = -(L*a*b) := by
    refine shifted_rows (A := A*C a) (B := B*C b) (R := R*C b)
      (by rw [natDegree_mul_C an]; exact h.da) (by rw [natDegree_mul_C bn]; exact h.db)
      (by rw [coeff_mul_C,ha]; exact mul_inv_cancel₀ (pow_ne_zero _ hu))
      (by rw [coeff_mul_C,hb]; exact mul_inv_cancel₀ (pow_ne_zero _ hu)) ?_
      (by rwa [degree_mul_C bn]) ?_ ?_
    · rw [derivative_mul,derivative_mul,derivative_C,derivative_C,map_mul,map_mul]
      linear_combination C a*C b*he
    · rw [coeff_mul_C,hr,ha]
      unfold b
      field_simp
    obtain ⟨T,hT⟩ := hv
    have hm : C a*C a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ an,map_one]
    exact ⟨C a⁻¹*T*C b,by linear_combination C b*hT - A*T*C b*hm⟩
  unfold a b at hx
  field_simp at hx
  linear_combination hx

end J2.Poles.Square
