module

public import J2.Fourteen360.Degree

/-! # Vanishing at the quadratic parameter zero -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open Polynomial Residue

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

def pole (δ : K) := X*(X-C δ)

private theorem along_vertical (p : Polynomial K) (P : Plane K) (i : ℕ) :
    coeffX (vertical p * P) i = p * coeffX P i := by
  rw [coeffX_mul,Finset.sum_eq_single_of_mem 0 (by simp),coeffX_zero,border_vertical,Nat.sub_zero]
  intro j _ hj
  have hz : coeffX (vertical p) j = 0 := by simpa [hj] using coeffX_x_vertical p 0 j
  rw [hz,zero_mul]

private theorem coeff_sum {ι : Type*} (s : Finset ι) (F : ι → Plane K) (i : ℕ) :
    coeffX (∑ t ∈ s, F t) i = ∑ t ∈ s, coeffX (F t) i := by
  ext j
  rw [coeffX_coeff,Polynomial.finsetSum_coeff]
  simp only [entry,MvPolynomial.coeff_sum,coeffX_coeff]

private theorem pole_ne (δ : K) : pole δ ≠ 0 :=
  mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)

theorem Inverted.factor (h : Inverted 3 P δ A) {i k : ℕ} (he : k+i = 3) :
    ∃ U : Polynomial K, coeffX (output 3 A) i = pole δ^k * U ∧ U.natDegree ≤ 2*i := by
  have hp : Five357.disc δ = J2.vertical (pole δ) := by simp [pole,Five357.disc]
  have hd : pole δ^(24+k) ∣ coeffX (Five357.disc δ^(8*3)*output 3 A) i := by
    rw [← h.through,P.as_sum]
    simp only [invert,map_sum,coeff_sum]
    apply Finset.dvd_sum
    intro m hm
    have hl := h.heavy _ hm
    have hu := h.box.degree _ hm
    rw [wt_inward] at hl
    rw [wt_dir] at hu
    erw [h.monomial hm,hp,
      show MvPolynomial.C (P.coeff m)*(x K^(m 0+m 1-7*3)*
        (J2.vertical (pole δ)^(16*3-(m 0+m 1))*y K^(m 1))) =
        x K^(m 0+m 1-7*3)*J2.vertical (C (P.coeff m)*(pole δ^(16*3-(m 0+m 1))*X^(m 1))) by
          simp; ring,coeffX_x_vertical]
    split_ifs with hj
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
    exact dvd_zero _
  rw [hp,← map_pow,along_vertical,pow_add] at hd
  obtain ⟨U,he'⟩ := (mul_dvd_mul_iff_left (pow_ne_zero 24 (pole_ne δ))).mp hd
  refine ⟨U,he',?_⟩
  by_cases hz : U = 0
  · simp [hz]
  have hv : Bound (axis 1) (output 3 A) (↑(6:ℕ)) := by rw [axis1]; exact h.vertical
  have hh := hv.horizontal_degree i
  rw [he',natDegree_mul (pow_ne_zero k (pole_ne δ)) hz,natDegree_pow,
    show (pole δ).natDegree = 2 by
      rw [pole,natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X,natDegree_X_sub_C]] at hh
  omega

end J2.Fourteen360
