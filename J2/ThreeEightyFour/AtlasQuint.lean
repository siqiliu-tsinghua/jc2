module

public import J2.ThreeEightyFour.AtlasRecast
public import J2.TwoRoots.Estimate
import J2.Factors

/-! # The quintic shift and cancellation at the finite axis -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open scoped Polynomial
open MvPolynomial Residue Cluster Poles TwoRoots

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

def stem (b c z w : K) : Plane K := y K + C z + C w*x K - C (b*c)*x K^2 + C b*x K^3

def quint (a b c z w : K) : Plane K := stem b c z w - C (c/a)*x K^4 - C a⁻¹*x K^5

def num (a b c z w : K) : Plane K :=
  C a*stem b c z w^2 - (y K+C z+C w*x K)*x K^4*(x K+C c) + C (b*c^2)*x K^6

theorem quint_eq (ha : a ≠ 0) (b c z w : K) :
    C a*quint a b c z w^2 + x K^4*quint a b c z w*(x K+C c) + C b*x K^8 =
      num a b c z w := by
  have hc : (C a : Plane K)*C a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  have he : C a*quint a b c z w + x K^4*(x K+C c) = C a*stem b c z w := by
    simp only [quint,div_eq_mul_inv,map_mul]
    linear_combination -(x K^4*(x K+C c))*hc
  calc
    _ = (C a*quint a b c z w + x K^4*(x K+C c))*quint a b c z w + C b*x K^8 := by ring
    _ = stem b c z w*(C a*stem b c z w - x K^4*(x K+C c)) + C b*x K^8 := by
      linear_combination (quint a b c z w + stem b c z w)*he
    _ = _ := by simp only [num,stem,map_mul,map_pow]; ring

theorem quint_dy (a b c z w : K) : pderiv 1 (quint a b c z w) = 1 := by
  simp [quint,stem,x,y]

theorem linear_bound (z w : K) : Bound (dir 1 1) (y K + C z + C w*x K) 1 :=
  ((bound_y K _).add ((bound_C _ z).mono (by decide))).add ((bound_x K _).C_mul w)

theorem stem_bound (b c z w : K) : Bound (dir 1 1) (stem b c z w) 3 := by
  have hx : Bound (dir 1 1) (x K) 1 := bound_x K _
  exact (((linear_bound z w).mono (by decide)).sub (((hx.pow 2).C_mul (b*c)).mono
    (by decide))).add ((hx.pow 3).C_mul b)

theorem num_bound (b c a z w : K) : Bound (dir 1 1) (num a b c z w) 6 := by
  have hx : Bound (dir 1 1) (x K) 1 := bound_x K _
  exact ((((stem_bound b c z w).pow 2).C_mul a).sub
    (((linear_bound z w).mul (hx.pow 4)).mul (hx.add ((bound_C _ c).mono
      (by decide))))).add ((hx.pow 6).C_mul (b*c^2))

theorem tx (K : Type*) [Field K] : Top (dir 1 1) (x K) 1 :=
  top_of_homogeneous (isWeightedHomogeneous_X K (dir 1 1) 0) (X_ne_zero _)

theorem quint_top (ha : a ≠ 0) (b c z w : K) :
    Top (dir 1 1) (quint a b c z w) 5 := by
  have hx := (tx K).bound
  have h : Bound (dir 1 1) (stem b c z w - C (c/a)*x K^4) 4 :=
    ((stem_bound b c z w).mono (by decide)).sub ((hx.pow 4).C_mul _)
  have hh : Top (dir 1 1) (C a⁻¹*x K^5) 5 := ((tx K).pow 5).C_mul (inv_ne_zero ha)
  refine ⟨(h.mono (by decide)).sub hh.bound,?_⟩
  rw [quint,map_sub,h.face_zero (by decide),zero_sub]
  exact neg_ne_zero.mpr hh.ne

end J2.ThreeEightyFour.Atlas
