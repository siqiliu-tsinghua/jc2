module

public import J2.Coefficients.Division

/-!
# Finite jets of rational differentials

The vertical variable is Y. All congruences used in splitting a denominator
are ordinary polynomial identities up to a multiple of X^N.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q R : Plane K} {n i j k m : ℕ}

def vertical : Polynomial K →ₐ[K] Plane K := Polynomial.aeval (y K)

@[simp] theorem vertical_C (c : K) : vertical (Polynomial.C c) = C c := Polynomial.aeval_C _ _
@[simp] theorem vertical_X : vertical Polynomial.X = y K := Polynomial.aeval_X _

@[simp] theorem border_vertical (p : Polynomial K) : border (vertical p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | monomial i c => simp [← Polynomial.C_mul_X_pow_eq_monomial]

theorem slice_vertical (p : Polynomial K) (j : ℕ) :
    slice (vertical p) j = Polynomial.C (p.coeff j) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,slice_add,hp,hq,Polynomial.coeff_add,map_add]
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,vertical_C,vertical_X,
      slice_scale,slice_y_pow,Polynomial.coeff_C_mul_X_pow]
    split <;> simp_all [eq_comm]

theorem slice_x_pow_mul (n : ℕ) (P : Plane K) (j : ℕ) :
    slice (x K^n*P) j = Polynomial.X^n*slice P j := by
  simpa using slice_along_mul (Polynomial.X^n) P j

theorem entry_x_pow_mul (h : i < n) (P : Plane K) (j : ℕ) :
    entry (x K^n*P) i j = 0 := by
  rw [← slice_coeff,slice_x_pow_mul]
  exact Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _) _ h

theorem x_pow_dvd (h : ∀ d ∈ P.support, n ≤ d 0) : x K^n ∣ P := by
  conv_rhs => rw [P.as_sum]
  refine Finset.dvd_sum fun d hd => ?_
  rw [monomial_pair]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (h _ hd)) _) _

theorem x_dvd (h : border P = 0) : x K ∣ P := by
  rw [← pow_one (x K)]
  apply x_pow_dvd
  intro d hd
  by_contra! he
  have hh := border_coeff P (d 1)
  rw [h,Polynomial.coeff_zero,← show d 0 = 0 by omega,idx_eta] at hh
  exact mem_support_iff.mp hd hh.symm

theorem x_dvd_entry (h : x K^n ∣ P) (hi : i < n) (j : ℕ) : entry P i j = 0 := by
  obtain ⟨U,rfl⟩ := h
  exact entry_x_pow_mul hi U j

/-- A numerator reduced modulo a monic polynomial of degree m. -/
abbrev Low (P : Plane K) (m : ℕ) := Bound (axis 1) P ((m:ℤ)-1)

theorem low_iff : Low P m ↔ ∀ j, m ≤ j → slice P j = 0 :=
  ⟨fun h _ hj => h.slice_zero (by omega),fun h => horizontal_bound fun j hj => h j (by omega)⟩

theorem low_of_pad (h : Low (x K^n*P) m) : Low P m := by
  rw [low_iff] at h ⊢
  intro j hj
  have hh := h j hj
  rw [slice_x_pow_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)

theorem low_pad (h : Low P m) (n : ℕ) : Low (x K^n*P) m := by
  simpa [axis] using ((bound_x K (axis 1)).pow n).mul h

theorem low_vertical {p : Polynomial K} (h : p.degree < m) : Low (vertical p) m := by
  apply low_iff.mpr
  intro j hj
  rw [slice_vertical,(Polynomial.degree_lt_iff_coeff_zero _ _).mp h j hj,map_zero]

theorem low_border (h : Low P m) : (border P).degree < m := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  rw [← slice_border,low_iff.mp h j hj,Polynomial.eval_zero]

theorem monic_vertical {p : Polynomial K} (hp : p.Monic) (hd : p.natDegree = m) :
    MonicY (vertical p) m := by
  constructor
  · apply horizontal_bound
    intro j hj
    rw [slice_vertical,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),map_zero]
  · rw [slice_vertical,← hd,Polynomial.coeff_natDegree,hp.leadingCoeff,map_one]

theorem MonicY.border_top (h : MonicY P m) : (border P).coeff m = 1 := by
  rw [← slice_border,h.top,Polynomial.eval_one]

theorem MonicY.border_ne (h : MonicY P m) : border P ≠ 0 := by
  intro he
  have := h.border_top
  rw [he,Polynomial.coeff_zero] at this
  exact zero_ne_one this

theorem MonicY.border_degree (h : MonicY P m) : (border P).natDegree = m := by
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_)
    (Polynomial.le_natDegree_of_ne_zero (h.border_top ▸ one_ne_zero))
  rw [← slice_border,h.bound.slice_zero (by omega),Polynomial.eval_zero]

theorem MonicY.border_monic (h : MonicY P m) : (border P).Monic := by
  rw [Polynomial.Monic,← Polynomial.coeff_natDegree,h.border_degree,h.border_top]

end J2
