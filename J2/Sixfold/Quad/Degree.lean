module

public import J2.Sixfold.Quad.Operator

/-! # The cubic and quartic factors forced by the three equations -/

@[expose] public section
noncomputable section
namespace J2.Sixfold.Quad
open Polynomial Twisted

variable {K : Type*} [Field K] {b c d m : Polynomial K} {A B D : K}

theorem low_degree {p : Polynomial K} {k : K} (h : (p-C k*(quad K)^4).natDegree ≤ 3) :
    p.natDegree ≤ 8 := by
  have he := natDegree_add_le_of_degree_le (h.trans (by decide : 3 ≤ 8))
    ((natDegree_C_mul_le k ((quad K)^4)).trans (by rw [natDegree_pow,quad_degree]))
  rwa [sub_add_cancel] at he

theorem Rows.low_degree (h : Rows b c d m A B D) : (J₀ b c d).natDegree ≤ 9 := by
  rw [← h.low]
  apply natDegree_add_le_of_degree_le
  · have := h.cap
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow]; omega)
  apply natDegree_mul_le.trans
  rw [natDegree_pow,quad_degree]
  have ht : (C B*X+C D).natDegree ≤ 1 := natDegree_add_le_of_degree_le
    ((natDegree_C_mul_le _ _).trans natDegree_X.le) (by simp)
  omega

variable [CharZero K]

theorem Rows.remainder (h : Rows b c d m A B D) :
    ∃ k : K, (b*c^2-d^2-C k*(quad K)^4).natDegree ≤ 3 := by
  apply W_low
  have ht := congrArg natDegree h.next
  rw [← map_ofNat (C : K →+* Polynomial K) (n := 6),
    natDegree_C_mul (by norm_num : (6:K) ≠ 0)] at ht
  rw [← ht,← map_ofNat (C : K →+* Polynomial K) (n := 2),← map_neg,← map_mul]
  exact (natDegree_C_mul_le _ _).trans h.cap

theorem degrees (hc : c ≠ 0) (hd : d ≠ 0) (hf : (c*d).natDegree = 7)
    (he : (b*c^2-d^2).natDegree ≤ 8) (hl : (J₀ b c d).natDegree ≤ 9) :
    c.natDegree = 3 ∧ d.natDegree = 4 ∧ b.natDegree ≤ 2 := by
  have hcd := mul_ne_zero hc hd
  have hs := hf
  rw [natDegree_mul hc hd] at hs
  rw [J₀,← map_ofNat (C : K →+* Polynomial K) (n := 6),
    ← map_ofNat (C : K →+* Polynomial K) (n := 3),mul_assoc,mul_assoc (C 3)] at hl
  have h₁ := W_cap 1 1 b
  have h₂ := W_cap 2 3 c
  have hg := natDegree_mul_le (p := c^2) (q := W 2 3 c)
  rw [natDegree_pow] at hg
  have hw := natDegree_mul_le (p := c*d) (q := W 1 1 b)
  rw [hf] at hw
  have hc' : 3 ≤ c.natDegree := by
    by_contra! hh
    have hi : 8 < (d^2).natDegree := by rw [natDegree_pow]; omega
    have ht := natDegree_add_eq_right_of_natDegree_lt (he.trans_lt hi)
    rw [sub_add_cancel] at ht
    have hb : b ≠ 0 := by intro hz; rw [hz,zero_mul,natDegree_zero] at ht; omega
    rw [natDegree_mul hb (pow_ne_zero _ hc),natDegree_pow,natDegree_pow] at ht
    have hW := W_degree hb (by omega : 1*b.natDegree ≠ 2*1)
    have hz : W 1 1 b ≠ 0 := by intro hz; simp [hz] at hW
    have hx := natDegree_mul hcd hz
    rw [hf,hW] at hx
    rw [natDegree_add_eq_left_of_natDegree_lt (by
      rw [natDegree_C_mul (by norm_num : (6:K) ≠ 0),natDegree_C_mul (by norm_num : (3:K) ≠ 0)]
      omega),natDegree_C_mul (by norm_num : (6:K) ≠ 0)] at hl
    omega
  have ht : (b*c^2).natDegree ≤ 8 := by
    have := natDegree_add_le_of_degree_le he (show (d^2).natDegree ≤ 8 by rw [natDegree_pow]; omega)
    rwa [sub_add_cancel] at this
  have hb : b = 0 ∨ b.natDegree+2*c.natDegree ≤ 8 := by
    by_cases hz : b = 0
    · exact .inl hz
    rw [natDegree_mul hz (pow_ne_zero _ hc),natDegree_pow] at ht
    exact .inr ht
  have hb' : b.natDegree ≤ 2 := by
    rcases hb with rfl|h
    · simp
    omega
  suffices c.natDegree ≤ 3 by omega
  by_contra! hh
  have := W_degree hc (by omega : 2*c.natDegree ≠ 2*3)
  have hz : W 2 3 c ≠ 0 := by intro hz; simp [hz] at this
  have hx := natDegree_mul (pow_ne_zero 2 hc) hz
  rw [natDegree_pow] at hx
  rw [natDegree_add_eq_right_of_natDegree_lt (by
    rw [natDegree_C_mul (by norm_num : (6:K) ≠ 0),natDegree_C_mul (by norm_num : (3:K) ≠ 0)]
    omega),natDegree_C_mul (by norm_num : (3:K) ≠ 0)] at hl
  omega

end J2.Sixfold.Quad
