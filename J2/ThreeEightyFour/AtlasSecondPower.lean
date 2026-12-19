module

public import J2.ThreeEightyFour.AtlasAxisOrder
import J2.Residue.Piece

/-! # The second factor from eight zeros of a polynomial of degree seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}


theorem bud_divides (hz : z ≠ 0) (hv : v ≠ 0) (hd : z ≠ v)
    (h₀ : X^4 ∣ f) (h₁ : 2 ≤ f.rootMultiplicity (-z)) (h₂ : 2 ≤ f.rootMultiplicity (v-z)) :
    bud z v ∣ f := by
  have h : -z ≠ v-z := by intro hh; apply hv; linear_combination -hh
  have hc := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))
  have ht := coprime_linear (z := (0:K)) (v := (X-C (-z))^2*(X-C (v-z))^2)
    (by simp [hz,sub_ne_zero.mpr hd])
  rw [map_zero,sub_zero] at ht
  rw [show bud z v = X^4*((X-C (-z))^2*(X-C (v-z))^2) by
    rw [bud_eq,twig,map_neg,map_sub,map_sub]
    ring]
  exact ht.pow_left.mul_dvd h₀ (hc.pow.mul_dvd
    ((pow_dvd_pow _ h₁).trans (pow_rootMultiplicity_dvd _ _))
    ((pow_dvd_pow _ h₂).trans (pow_rootMultiplicity_dvd _ _)))

theorem initial_factor (hp : Bound hor R (-4)) : X^4 ∣ border R := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [border_coeff]
  by_contra hn
  have he := hp _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_inward,idx_left,idx_right] at he
  omega

variable [CharZero K]

theorem ChainData.twice (h : ChainData P Q S I M D z v d e) (p : Axial P Q T z) (q : DoubleSite P Q H W z v) :
    x K^2 ∣ residual S I := by
  obtain ⟨R,he⟩ := h.first_pad
  have hh := h.residual_s
  have hl := h.residual_size
  rw [he,← pow_one (x K)] at hh hl
  have hd : (border R).natDegree ≤ 7 := border_degree (strip_x hl (by decide))
  have ht := initial_factor (strip_x hh (by decide))
  have hz : border R = 0 := by
    by_contra hn
    have hb := bud_divides h.raw.zn h.raw.vn h.raw.diff ht
      (h.left_order p he hn) (h.light_order q he hn)
    have hu := natDegree_le_of_dvd hb hn
    rw [bud_eq,natDegree_pow,twig_degree] at hu
    omega
  rw [he,pow_two]
  exact mul_dvd_mul_left _ (x_dvd hz)

theorem ChainData.descend (h : ChainData P Q S I M D z v d e) (p : Axial P Q T z) (q : DoubleSite P Q H W z v) :
    ∃ T' X', residual I M = x K^2*T' ∧ secondDiff S I M = x K^4*X' := by
  have ht := h.second_pad (h.twice p q)
  have hx := h.fourth_pad ht
  obtain ⟨T',he⟩ := ht
  obtain ⟨X',hu⟩ := hx
  exact ⟨T',X',he,hu⟩

end J2.ThreeEightyFour.Atlas
