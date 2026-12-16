module

public import J2.FourClusters.Coefficients

/-! # The two angle laws exclude the real factor ratios and the intersection ratio -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue

variable {K : Type*} [Field K] {P Q U V W : Plane K}
  {J u v w a b c d e l r s t z : K} {f g : K[X]} {i j n m : ℕ}

open GD (Agree)

variable {G : Quart K} {A B : Cubic K}

variable {p q k o : K}

/-- Negative squares in the two possible physical angles, expressed
as a rational polynomial over an arbitrary characteristic-zero field. -/
def Ratio (z : K) : Prop := (3*z^2+1)*(225*z^4+174*z^2+25) = 0

variable [CharZero K]

theorem Pair.ratio (h : Pair J l a b k o) (he : -a = 3*b*z) : Ratio z := by
  obtain ⟨v,hi,ho⟩ := h.values
  have ht := hi.quad
  rw [show a = -(3*b*z) from neg_eq_iff_eq_neg.mp he] at ht
  have hn := h.outside
  have hv : (3*z^2+1)*(5*(3*z^2-1)*b^2-8*v*J) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (243:K) ≠ 0) (pow_ne_zero 2 hn))
    linear_combination ht-9*ho.quad
  unfold Ratio
  rcases mul_eq_zero.mp hv with hz|hz
  · rw [hz,zero_mul]
  apply mul_eq_zero_of_right
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (5:K) ≠ 0) (pow_ne_zero 4 hn))
  linear_combination 4*ho.quad + (40*v*J+25*(3*z^2-1)*b^2+108*b^2)*hz

namespace Ratio

theorem ne (h : Ratio z) : z ≠ 0 := by
  rintro rfl
  norm_num [Ratio] at h

theorem one (h : Ratio z) : z-1 ≠ 0 := by
  intro he
  norm_num [Ratio,sub_eq_zero.mp he] at h

theorem third (h : Ratio z) : 3*z-1 ≠ 0 := by
  intro he
  have hz : z = 1/3 := by linear_combination he/3
  norm_num [Ratio,hz] at h

theorem distinct (h : Ratio z) : 27*z^2-32*z+9 ≠ 0 := by
  intro he
  unfold Ratio at h
  apply (by norm_num : (881408:K) ≠ 0)
  linear_combination (17216-21087*z)*h+
    (527175*z^5+194400*z^4+638082*z^3+215136*z^2+236751*z+50112)*he

theorem contact (h : Ratio z) : 2*z^2-z+1 ≠ 0 := by
  intro he
  unfold Ratio at h
  apply (by norm_num : (70816:K) ≠ 0)
  linear_combination (3210*z-647)*h+
    (-1083375*z^5-323325*z^4-818910*z^3-6138*z^2+6741*z+86991)*he

end Ratio

end J2.FourClusters
