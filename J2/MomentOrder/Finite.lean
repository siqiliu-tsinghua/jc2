module

public import J2.MomentOrder.Infinity

/-! # Finite pole bounds for the first surviving rational moment -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q R : Plane K} {A : K[X]} {z : K} {m d : ℕ}

theorem below_translate (h : Below P Q m d) (z : K) :
    Below (translateX z P) (translateX z Q) m d := by
  apply Below.of_monomials
  intro j hj
  obtain ⟨B,S,hB,g,hs⟩ := h.monomial hj
  have ht := g.translate z
  rw [map_mul,map_pow,show translateX z (y K) = y K from subst_y _ _] at ht
  exact ⟨_,_,mt comp_X_add_C_eq_zero_iff.mp hB,ht,by rw [slice_translateX,hs,zero_comp]⟩

/-- At a zero of order l < m of the top row, the first surviving
moment of index d has pole order at most floor((d+1)l/m). -/
theorem finite [CharZero K] [IsAlgClosed K]
    (h : Fraction P (y K^d*Q) m A R) (hb : Below P Q m d)
    (hp : Bound (axis 1) P m) (hj : Keller (translateX z P) (translateX z Q))
    (ha : A*slice P m ≠ 0) (hr : slice R (m-1) ≠ 0)
    (hz : (slice P m).rootMultiplicity z < m) :
    (A*slice P m).rootMultiplicity z*m ≤ (slice R (m-1)).rootMultiplicity z*m +
      (d+1)*(slice P m).rootMultiplicity z := by
  have h' := h.translate z
  rw [map_mul,map_pow,show translateX z (y K) = y K from subst_y _ _] at h'
  have coeff (U : Plane K) (n : ℕ) (hn : slice U n ≠ 0) :
      (slice (translateX z U) n).coeff ((slice U n).rootMultiplicity z) ≠ 0 := by
    rw [slice_translateX,rootMultiplicity_eq_natTrailingDegree]
    exact fun ht => hn (comp_X_add_C_eq_zero_iff.mp (trailingCoeff_eq_zero.mp ht))
  have hle : (m:ℤ) ≤ m*m := le_mul_of_one_le_right (by omega) (by omega)
  have ht := signed_direction h' (below_translate hb z) (hp.translateX_y z) (by omega)
    (by decide) (hp.finite hz) (along_finite A z m) (by ring)
    (coeff _ _ (right_ne_zero_of_mul ha)) (coeff _ _ hr) (jac_source hj) (by decide)
    (by norm_num; omega) (by norm_num; rw [sub_mul,one_mul]; omega)
  rw [rootMultiplicity_mul ha]
  norm_num at ht
  zify
  linear_combination ht

end J2.MomentOrder
