module

public import J2.Quartic.Parts

/-! # Determination of the polynomial part of the three-halves power -/

@[expose] public section
noncomputable section
namespace J2.Quartic
open Polynomial

variable {K : Type*} [Field K] {A B S R T U E : Polynomial K} {J : K}

def balance (S R T U : Polynomial K) :=
  4*(derivative S*U)-S*derivative U+2*(R*derivative T)-3*(derivative R*T)

def err (B S R T : Polynomial K) := 2*(B-S^3)-6*(S*R)-3*T

theorem balance_degree [CharZero K] (hs : S.natDegree = 4) (hr : R.natDegree ≤ 3)
    (ht : T.natDegree ≤ 2) (hu : U.natDegree ≤ 3) :
    (balance S R T U).natDegree ≤ 6 := by
  have h₁ := natDegree_mul_le (p := derivative S) (q := U)
  have h₂ := natDegree_mul_le (p := R) (q := derivative T)
  have h₃ := natDegree_mul_le (p := derivative R) (q := T)
  rw [natDegree_derivative] at h₁ h₂ h₃
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le
    ((natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)))
    (natDegree_mul_le.trans ?_)) (natDegree_mul_le.trans ?_)) <;>
    norm_num [natDegree_derivative] <;> omega

theorem err_degree (h : Terminal A B J) (hm : S.Monic) (hs : S.natDegree = 4)
    (hr : R.natDegree ≤ 3) (ht : T.natDegree ≤ 2) :
    (err B S R T).natDegree ≤ 11 := by
  have hh : (S^3).natDegree = 12 := by rw [natDegree_pow,hs]
  have hl : (B-S^3).natDegree ≤ 11 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_sub]
    by_cases hn' : n = 12
    · rw [hn',← h.b,h.bm.coeff_natDegree,h.b,← hh,(hm.pow 3).coeff_natDegree,sub_self]
    rw [coeff_eq_zero_of_natDegree_lt (show B.natDegree < n by rw [h.b]; omega),
      coeff_eq_zero_of_natDegree_lt (show (S^3).natDegree < n by omega),sub_self]
  have := natDegree_mul_le (p := S) (q := R)
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))) (natDegree_mul_le.trans ?_))
    <;> norm_num <;> omega

variable [CharZero K]

theorem op_small (ha : A.natDegree = 8) (he : E.natDegree ≤ 11)
    (ho : (op 3 2 A E).natDegree ≤ 6) : E = 0 := by
  by_contra hn
  by_cases hz : E.natDegree = 0
  · have hc : derivative A ≠ 0 := by simp [derivative_eq_zero,ha]
    simp only [op,derivative_eq_zero.mpr hz,mul_zero,sub_zero] at ho
    rw [mul_assoc,natDegree_mul (by norm_num) (mul_ne_zero hn hc),natDegree_mul hn hc,
      natDegree_derivative,ha] at ho
    omega
  have := leading 3 2 (show 0 < A.natDegree by omega) (show 0 < E.natDegree by omega)
    (rfl : _ = op 3 2 A E) (by omega)
  omega

theorem Terminal.balance (h : Terminal A B J) (hm : S.Monic) (hs : S.natDegree = 4)
    (hr : R.natDegree ≤ 3) (ht : T.natDegree ≤ 2) (hu : U.natDegree ≤ 3)
    (he : A = S^2+2*R) (hf : R^2-S*T = U) :
    6*Quartic.balance S R T U = 2*C J := by
  have hi : op 3 2 A (err B S R T) = 6*Quartic.balance S R T U-2*C J := by
    have hh := h.top
    rw [he] at hh
    rw [he,← hf]
    norm_num [op,err,Quartic.balance,derivative_mul,derivative_pow,map_ofNat] at hh ⊢
    linear_combination -2*hh
  have hd := balance_degree hs hr ht hu
  have hl : (op 3 2 A (err B S R T)).natDegree ≤ 6 := by
    rw [hi]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
    <;> norm_num
    exact hd
  rw [op_small h.a (err_degree h hm hs hr ht) hl] at hi
  simp [op] at hi
  linear_combination -hi

end J2.Quartic
