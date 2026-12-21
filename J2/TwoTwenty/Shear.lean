module

public import J2.TwoTwenty.Cramer

/-! # Removing the fifth coefficient in the first Cramer determinant -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] {r s : ℕ} {δ J : K} {f g F G H I b : Polynomial K}

/-- For the two degree pairs these exponents are 1 and 2 respectively. -/
def subtract (r : ℕ) (c : K) (f G : Polynomial K) :=
  G - C c*X^5*f^(4-r)

def subtractNext (r : ℕ) (c : K) (f F I : Polynomial K) :=
  I - C c*X^5*((↑(4-r:ℕ):Polynomial K)*f^(3-r)*F)

theorem shear_rows (h : Rows r s δ J f g F G H I)
    (ht : r = 3 ∧ s = 4 ∨ r = 2 ∧ s = 5) (c : K) :
    Rows r s δ J f g F (subtract r c f G) H (subtractNext r c f F I) := by
  refine ⟨h.pure,?_,?_⟩
  · rw [← h.first]
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [subtract,linear,pair,GD.radial,derivative_mul,derivative_pow,map_ofNat] <;> ring
  · rw [← h.second]
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [subtract,subtractNext,linear,pair,GD.radial,derivative_mul,derivative_pow,map_ofNat] <;> ring

theorem shear_coeff (hf : f.coeff 0 = 1)
    (c : K) : (wedge r s f g F (subtract r c f G)).coeff 5 =
      (wedge r s f g F G).coeff 5-r*c := by
  have he : wedge r s f g F (subtract r c f G) =
      wedge r s f g F G-X^5*(C c*((r:Polynomial K)*(f*f^(4-r)))) := by
    rw [wedge,subtract,wedge]
    ring
  have hx := coeff_X_pow_mul (C c*((r:Polynomial K)*(f*f^(4-r)))) 5 0
  rw [zero_add] at hx
  rw [he,coeff_sub,hx]
  rw [coeff_zero_eq_eval_zero,eval_mul,eval_C,eval_mul,eval_natCast,eval_mul,eval_pow,
    ← coeff_zero_eq_eval_zero,hf,one_pow,one_mul,mul_one,mul_comm c]

theorem LocalFrame.shear (h : LocalFrame r s δ J f g F G H I) (c : K) :
    LocalFrame r s δ J f g F (subtract r c f G) H (subtractNext r c f F I) := by
  refine ⟨shear_rows h.toRows h.types c,h.types,h.lead,h.dF,?_,h.dH,?_,h.low,h.small⟩
  · apply (natDegree_sub_le ..).trans
    refine max_le h.dG (natDegree_mul_le.trans ?_)
    rw [natDegree_pow,h.pure.df]
    have := (natDegree_C_mul_le c (X^5)).trans_eq (natDegree_X_pow 5)
    rcases h.types with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · apply (natDegree_sub_le ..).trans
    refine max_le h.dI (natDegree_mul_le.trans (Nat.add_le_add
      ((natDegree_C_mul_le ..).trans_eq (natDegree_X_pow 5)) (natDegree_mul_le.trans
        (Nat.add_le_add (b := (3-r)*(r*9/2)) ?_ h.dF)) |>.trans ?_))
    · rw [← map_natCast C]
      exact (natDegree_C_mul_le ..).trans_eq (by rw [natDegree_pow,h.pure.df])
    · rcases h.types with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem Frame.shear (h : Frame r s δ J f g F G H I b) (c : K) :
    Frame r s δ J f g F (subtract r c f G) H (subtractNext r c f F I) b :=
  ⟨h.toLocalFrame.shear c,h.physical⟩

theorem LocalFrame.normalize [CharZero K] (h : LocalFrame r s δ J f g F G H I) :
    ∃ G' I', LocalFrame r s δ J f g F G' H I' ∧ (wedge r s f g F G').coeff 5 = 0 := by
  have hr : (r:K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.types; omega)
  refine ⟨_,_,h.shear ((wedge r s f g F G).coeff 5/r),?_⟩
  rw [shear_coeff h.pure.f0,mul_div_cancel₀ _ hr,sub_self]

theorem Frame.normalize [CharZero K] (h : Frame r s δ J f g F G H I b) :
    ∃ G' I', Frame r s δ J f g F G' H I' b ∧ (wedge r s f g F G').coeff 5 = 0 :=
  by
  obtain ⟨G',I',hf,hz⟩ := h.toLocalFrame.normalize
  exact ⟨G',I',⟨hf,h.physical⟩,hz⟩

end J2.TwoTwenty
