module

public import J2.ThreeFives.Layers

/-! # The cubic term in the first Cramer determinant -/

@[expose] public section
noncomputable section
namespace J2.ThreeFives
open Polynomial

variable {K : Type*} [Field K] {r s e i j k m n : ℕ} {J a b c L d h u v : K}
    {f g F G H I A B T W U V Z : Polynomial K}
local notation "D" => GD.radial
open TwoTwenty (wedge)

/-- For the two degree pairs these exponents are 1 and 2 respectively. -/
def subtract (r : ℕ) (c : K) (f G : Polynomial K) :=
  G - C c*X^3*f^(4-r)

def subtractNext (r : ℕ) (c : K) (f F I : Polynomial K) :=
  I - C c*X^3*((↑(4-r:ℕ):Polynomial K)*f^(3-r)*F)

theorem shear_rows (h : Rows r s J u f g F G H I)
    (ht : r = 3 ∧ s = 4 ∨ r = 2 ∧ s = 5) (c : K) :
    Rows r s J u f g F (subtract r c f G) H (subtractNext r c f F I) := by
  refine ⟨h.pure,?_,?_⟩
  · rw [← h.first]
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [subtract,linear,pair,GD.radial,derivative_mul,derivative_pow,map_ofNat] <;> ring
  · rw [← h.second]
    rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [subtract,subtractNext,linear,pair,GD.radial,derivative_mul,derivative_pow,map_ofNat] <;> ring

theorem shear_coeff (hf : f.coeff 0 = 1)
    (c : K) : (wedge r s f g F (subtract r c f G)).coeff 3 =
      (wedge r s f g F G).coeff 3-r*c := by
  have he : wedge r s f g F (subtract r c f G) =
      wedge r s f g F G-X^3*(C c*((r:Polynomial K)*(f*f^(4-r)))) := by
    rw [wedge,subtract,wedge]
    ring
  have hx := coeff_X_pow_mul (C c*((r:Polynomial K)*(f*f^(4-r)))) 3 0
  rw [zero_add] at hx
  rw [he,coeff_sub,hx]
  rw [coeff_zero_eq_eval_zero,eval_mul,eval_C,eval_mul,eval_natCast,eval_mul,eval_pow,
    ← coeff_zero_eq_eval_zero,hf,one_pow,one_mul,mul_one,mul_comm c]

theorem Layers.shear (h : Layers r s J u L b d f g F G H I) (c : K) :
    Layers r s J u L b d f g F (subtract r c f G) H (subtractNext r c f F I) := by
  have hf := h.pure.df
  have hF := h.dF
  have hG := h.dG
  have hI := h.dI
  have hd := (natDegree_C_mul_le c ((X:Polynomial K)^3)).trans_eq (natDegree_X_pow 3)
  refine ⟨h.pure,shear_rows h.rows h.pure.types c,h.ln,h.axis,hF,?_,h.dH,?_⟩
  · have hv := natDegree_sub_le G (C c*X^3*f^(4-r))
    have ht := natDegree_mul_le (p := C c*X^3) (q := f^(4-r))
    rw [natDegree_pow] at ht
    unfold subtract
    rcases h.pure.types with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have ht : (C c*X^3*((↑(4-r:ℕ):Polynomial K)*f^(3-r)*F)).natDegree ≤
      3+((3-r)*f.natDegree+F.natDegree) := by
    refine natDegree_mul_le.trans (Nat.add_le_add hd
      (natDegree_mul_le.trans (Nat.add_le_add ?_ le_rfl)))
    rw [← map_natCast C]
    exact (natDegree_C_mul_le ..).trans_eq (natDegree_pow ..)
  have hv := natDegree_sub_le I (C c*X^3*((↑(4-r:ℕ):Polynomial K)*f^(3-r)*F))
  unfold subtractNext
  rcases h.pure.types with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem Layers.normalize [CharZero K] (h : Layers r s J u L b d f g F G H I) :
    ∃ G' I', Layers r s J u L b d f g F G' H I' ∧ (wedge r s f g F G').coeff 3 = 0 := by
  have hr : (r:K) ≠ 0 := Nat.cast_ne_zero.mpr (by have := h.pure.left; omega)
  refine ⟨_,_,h.shear ((wedge r s f g F G).coeff 3/r),?_⟩
  rw [shear_coeff h.pure.f0,mul_div_cancel₀ _ hr,sub_self]

end J2.ThreeFives
