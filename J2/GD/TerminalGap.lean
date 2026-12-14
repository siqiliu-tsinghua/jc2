module

public import J2.GD.Positive.Power
public import J2.Poles.EndForm

/-! # Power gap at a terminal angle with its actual leading scale -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial GD

variable {K : Type*} [Field K] [CharZero K] {A B : Polynomial K} {u L : K}
    {r s k b : ℕ}

/-- The leading terms of the two powers cancel with a precise drop in
degree. The common amplitude need not be one. -/
theorem EndForm.power_gap (h : EndForm r s k b A B u L)
    (hr : 0 < r) (hs : 0 < s) (hk : 0 < k) (hl : L ≠ 0) :
    B^r-A^s ≠ 0 ∧ A.natDegree+(B^r-A^s).natDegree = (r-1)*B.natDegree+1 := by
  have ha : A ≠ 0 := by
    intro hz
    exact (Nat.mul_pos hr hk).ne' (h.da.symm.trans (by simp [hz]))
  have hb : B ≠ 0 := by
    intro hz
    exact (Nat.mul_pos hs hk).ne' (h.db.symm.trans (by simp [hz]))
  have h₁ : theta s r A B = X * (-C L) := by
    rw [theta_eq]
    linear_combination -X*h.eqn
  have he := theta_power A B s hr
  rw [h₁] at he
  have ht := neg_ne_zero.mpr (C_ne_zero.mpr hl)
  have hv := mul_ne_zero (pow_ne_zero (r-1) hb) (mul_ne_zero X_ne_zero ht)
  have hn : B^r-A^s ≠ 0 := by
    intro hz
    rw [hz,theta_eq] at he
    exact hv (by simpa using he.symm)
  have heq : r*B.natDegree = s*A.natDegree := by rw [h.da,h.db];ring
  have hd : (B^r-A^s).natDegree < s*A.natDegree := by
    apply degree_drop
    · exact (natDegree_sub_le ..).trans (by rw [natDegree_pow,natDegree_pow,heq,max_self])
    · have hA : A.leadingCoeff = u^r := by rw [leadingCoeff,h.da,h.leadA]
      have hB : B.leadingCoeff = u^s := by rw [leadingCoeff,h.db,h.leadB]
      have h₁ : (B^r).natDegree = s*A.natDegree := (natDegree_pow ..).trans heq
      rw [coeff_sub,← h₁,coeff_natDegree,h₁,← natDegree_pow,coeff_natDegree,
        leadingCoeff_pow,leadingCoeff_pow,hA,hB,← pow_mul,← pow_mul,mul_comm s r,sub_self]
    exact Nat.mul_pos hs (by rw [h.da];exact Nat.mul_pos hr hk)
  have hh := (theta_degree (m := s) (n := 1) ha hn (by rw [one_mul];exact hd.ne')).2
  rw [he,natDegree_mul (pow_ne_zero _ hb) (mul_ne_zero X_ne_zero ht),natDegree_pow,
    natDegree_X_mul ht,natDegree_neg,natDegree_C,zero_add] at hh
  exact ⟨hn,hh.symm⟩

end J2
