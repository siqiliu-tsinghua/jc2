module

import J2.Twisted.Raw
public import J2.ThreeEightyFour.AtlasBendNonzero

/-! # Choose a shear and determine the three quartic leading forms -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ} {S T N D : Plane K} {d t e l : K} {u A B : ℤ} {g : K[X]}

variable {I M : Plane K}

variable {F : Plane K}

variable {Y : Plane K} {κ ρ : K}

theorem degree_drop (hf : f.natDegree ≤ n+1) (hz : f.coeff (n+1) = 0) :
    f.natDegree ≤ n := by
  by_cases ht : f = 0
  · simp [ht]
  by_contra hh
  rw [← show f.natDegree = n+1 by omega] at hz
  exact leadingCoeff_ne_zero.mpr ht hz

theorem three_factors (hy : Bound hor Y (-2)) (ht : (band hor (-2) Y).coeff 2 = 0)
    (ha : (border Y).eval (-z) = 0) (hz : z ≠ 0) :
    X^3*(X+C z) ∣ border Y := by
  have hc := coprime_linear (z := 0) (v := X+C z) (by simp [hz])
  rw [map_zero,sub_zero] at hc
  apply hc.pow_left.mul_dvd
  · apply X_pow_dvd_iff.mpr
    intro i hi
    by_cases he : i = 2
    · subst i
      exact (band_border Y 2).symm.trans ht
    rw [border_coeff]
    by_contra hn
    have hb := hy _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_inward,idx_left,idx_right] at hb
    omega
  · simpa using dvd_iff_isRoot.mpr (show (border Y).IsRoot (-z) from ha)

variable [CharZero K] [IsAlgClosed K]

theorem Reduced.trim (h : Reduced P Q S I M D N F z v d e) (hk : Crown N F z v κ) :
    ∃ ρ Y V, Bend N F M Y V z v κ ρ ∧ (band hor (-2) Y).coeff 2 = 0 := by
  obtain ⟨Y,V,u⟩ := h.bend hk 0
  let t := -(band hor (-2) Y).coeff 2 / (κ^2*z^2)
  refine ⟨_,_,_,u.shift t,?_⟩
  rw [map_add,band_C,h.f_row hk,coeff_add,coeff_C_mul,coeff_C_mul,ray_pair_coeff,
    mul_one,div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hk.kn) (pow_ne_zero _ h.data.raw.zn)),
    add_neg_cancel]

theorem Bend.forms (u : Bend N F M Y V z v κ ρ) (h : Reduced P Q S I M D N F z v d e) (ht : (band hor (-2) Y).coeff 2 = 0) :
    ∃ l : K, l ≠ 0 ∧ border Y = C l*(X^3*(X+C z)) ∧
      border V = C (l/κ)^2*X^4 := by
  obtain ⟨l,hl,hy⟩ := Twisted.scalar_of_dvd (u.nonzero h)
    (three_factors (u.y_order h) ht (u.at_axis h) h.data.raw.zn) (by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (X_add_C_ne_zero _),natDegree_X_pow,
        natDegree_X_add_C]
      exact border_degree (u.y_size h))
  refine ⟨l,hl,hy,?_⟩
  apply mul_left_cancel₀ h.f_nz
  rw [← u.border_eq h,hy,u.head.quartic,basePair,
    show C l = C (l/κ)*C κ by rw [← map_mul,div_mul_cancel₀ _ u.head.kn]]
  ring

end J2.ThreeEightyFour.Atlas
