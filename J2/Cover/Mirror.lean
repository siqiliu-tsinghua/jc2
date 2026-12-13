module

public import J2.Cover.Input
public import J2.Residue.Mirror

/-! # The two equal multiplicities on a quadratic cover -/

@[expose] public section
noncomputable section
namespace J2
open Residue

variable {K : Type*} [Field K] {P Q : Plane K} {m n r s B c : ℕ} {f : Polynomial K} {J z : K}

theorem Congruent.mirror (h : Congruent P 2 m) :
    Residue.mirror P = MvPolynomial.C ((-1:K)^m)*P := by
  ext d
  rw [← idx_eta d]
  change entry (Residue.mirror P) _ _ = entry _ _ _
  rw [mirror_entry,entry_scale]
  by_cases he : entry P (d 0) (d 1) = 0
  · rw [he,mul_zero,mul_zero]
  unfold entry at he
  rw [idx_eta] at he
  have hv := h d (MvPolynomial.mem_support_iff.mpr he)
  unfold Nat.ModEq at hv
  rw [← Nat.mod_add_div (d 0+d 1) 2,hv,pow_add,pow_mul,neg_one_sq,one_pow,mul_one]
  conv_rhs =>
    lhs
    rw [← Nat.mod_add_div m 2,pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

theorem Congruent.odd (h : Congruent P 2 m) (hm : Odd m) :
    Residue.mirror P = -P := by rw [h.mirror,hm.neg_one_pow,map_neg,map_one,neg_one_mul]

namespace Cover
open Polynomial

theorem Data.odd (h : Data 3 5 7 c 2 P Q f J) : f.comp (-X) = -f := by
  have h₁ := mirror_border P
  have h₂ := mirror_border Q
  rw [h.left.odd ⟨10,rfl⟩,map_neg,h.axis.first,pow_comp] at h₁
  rw [h.right.odd ⟨17,rfl⟩,map_neg,h.axis.second,pow_comp] at h₂
  apply mul_right_cancel₀ (pow_ne_zero 5 h.monic.ne_zero)
  linear_combination -(f.comp (-X))*h₂ + ((f.comp (-X))^3-f^3)*h₁

theorem odd_order (hf : f ≠ 0) (ho : f.comp (-X) = -f) (z : K) :
    f.rootMultiplicity (-z) = f.rootMultiplicity z := by
  have ht := order_comp (z := z) (g := -X) hf (by simp)
  rw [ho,show -f = C (-1)*f by simp,
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr (by simp)) hf),rootMultiplicity_C,
    zero_add,eval_neg,eval_X] at ht
  exact ht.symm

theorem odd_factor {g : Polynomial K} (ho : f.comp (-X) = -f)
    (he : f = (X-C z)^2*g) : f = (X-C (-z))^2*(-g.comp (-X)) := by
  conv_lhs at ho => rw [he,mul_comp,mirror_power]
  rw [neg_one_sq,map_one,one_mul] at ho
  linear_combination ho

end Cover
end J2
