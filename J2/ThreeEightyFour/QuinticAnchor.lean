module

public import J2.ThreeEightyFour.QuinticMap

/-! # Two odd entries detect the cubic factor at the original vertex -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Quintic
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V S T : Plane K} {z w a c J : K} {f G : K[X]} {i j n b m q : ℕ}

omit [IsAlgClosed K]

omit [CharZero K] in
private theorem conv (G f : K[X]) (i : ℕ) :
    (G*f).coeff i = ∑ j ∈ Finset.range (i+1), G.coeff j*f.coeff (i-j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => G.coeff j*f.coeff k)]

private theorem cubic (hd : G.natDegree = 3) (hn : G.coeff 0 ≠ 0)
    (h₁ : (G^5).coeff 1 = 0) (h₃ : (G^5).coeff 3 = 0) : False := by
  have he : G^5 = G*G*G*G*G := by ring
  have ha : G.coeff 1 = 0 := by
    apply (mul_eq_zero.mp (show 5*G.coeff 0^4*G.coeff 1 = 0 from ?_)).resolve_left (by
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
    rw [he] at h₁
    norm_num [conv,Finset.sum_range_succ] at h₁
    linear_combination h₁
  have ht : G.coeff 3 ≠ 0 := by
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hd)
  apply mul_ne_zero (mul_ne_zero (by norm_num : (5:K) ≠ 0) (pow_ne_zero 4 hn)) ht
  rw [he] at h₃
  norm_num [conv,Finset.sum_range_succ,ha] at h₃
  linear_combination h₃

omit [CharZero K] in
theorem Parent.factor (h : Parent P Q f J) :
    ∃ G : K[X], f = X^5*G ∧ G.natDegree = 3 ∧ G.coeff 0 ≠ 0 := by
  obtain ⟨G,hf,hn⟩ := order_factor h.monic.ne_zero 0
  rw [map_zero,sub_zero,h.origin] at hf
  have hd := h.degree
  rw [hf,natDegree_mul (pow_ne_zero _ X_ne_zero) (by rintro rfl; simp at hn),
    natDegree_X_pow] at hd
  exact ⟨G,hf,by omega,by rwa [coeff_zero_eq_eval_zero]⟩

theorem Parent.anchor (h : Parent P Q f J) (a : K) (ha : a ≠ 0)
    (h₁ : entry (MvPolynomial.C a*view 25 P) 3 1 = 0)
    (h₃ : entry (MvPolynomial.C a*view 25 P) 9 3 = 0) : False := by
  obtain ⟨G,hf,hd,hn⟩ := h.factor
  have he : border P = X^25*G^5 := by rw [h.first,hf,mul_pow,← pow_mul]
  rw [entry_scale,mul_eq_zero,or_iff_right ha,read h.hp (i := 0) (j := 26)
    (by decide) (by decide),entry,← border_coeff,he,show 26 = 25+1 by decide,coeff_X_pow_mul] at h₁
  rw [entry_scale,mul_eq_zero,or_iff_right ha,read h.hp (i := 0) (j := 28)
    (by decide) (by decide),entry,← border_coeff,he,show 28 = 25+3 by decide,coeff_X_pow_mul] at h₃
  exact cubic hd hn h₁ h₃

end J2.ThreeEightyFour.Quintic
