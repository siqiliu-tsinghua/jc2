module

public import J2.ThreeNinetyOne.Eleven.Response

/-! # Degree loss at the integral resonance -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q R A B : Plane K} {J β δ z u v : K} {i j n m : ℕ}
    {f g a b p q t s : K[X]}

theorem critical [CharZero K] (hf : f.natDegree = 22) (hg : g.natDegree ≤ 33)
    (hJ : J ≠ 0) (h : GD.theta 6 4 f g = 6*C J*X^31*p) : p.natDegree ≤ 23 := by
  by_cases hp : p = 0
  · simp [hp]
  have hd : (GD.theta 6 4 f g).natDegree < 55 := by
    rcases hg.eq_or_lt with he | he
    · have hd := GD.theta_drop (m:=6) (n:=4) (f:=f) (g:=g) (by omega) (by omega)
      omega
    exact lt_of_le_of_lt (GD.theta_le _ _ _ _) (by omega)
  have hn := mul_ne_zero (by norm_num : (6:K[X]) ≠ 0) (C_ne_zero.mpr hJ)
  rw [h,natDegree_mul (mul_ne_zero hn (pow_ne_zero _ X_ne_zero)) hp,
    natDegree_mul hn (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at hd
  omega

theorem System.sharp [CharZero K] (h : System f g a b p q t s β z J) :
    ∃ (u v : K) (r l : K[X]), 43*β*u = -1 ∧ a = drift 24 4 u v f ∧
      r.natDegree ≤ 38 ∧ l.natDegree ≤ 33 ∧
      GD.theta 7 4 f r = 7*C J*X^37*corrected₂ f a p u v z ∧
      GD.theta 6 4 f l = 6*C J*X^31*corrected₃ f a p t u v z ∧
      (corrected₂ f a p u v z).natDegree ≤ 23 ∧ (corrected₃ f a p t u v z).natDegree ≤ 23 := by
  obtain ⟨u,v,r,l,hu,ha,hr,hl,hs,ht⟩ := h.reduced
  exact ⟨u,v,r,l,hu,ha,hr,hl,hs,ht,(h.corrections u v).1,
    critical h.degrees.1 hl h.jn ht⟩

end J2.ThreeNinetyOne.Eleven
