module

public import J2.Fourteen360.Regular

/-! # The second and third centered coefficients of a sextic -/

@[expose] public section
noncomputable section
namespace J2.Fourteen360
open MvPolynomial Residue Cluster
open Five357 (disc quad line push Pull)

variable {K : Type*} [Field K] {P Q A B M N : Plane K} {J δ c : K} {n : ℕ}

def pair (P : Plane K) := 12*slice P 4*slice P 6 - 5*slice P 5^2
def triple (P : Plane K) := 27*slice P 3*slice P 6^2 - 18*slice P 5*slice P 4*slice P 6 + 5*slice P 5^3

private theorem slices (n j : ℕ) (p : ℕ → Plane K) :
    slice (∑ i ∈ Finset.range n, p i) j = ∑ i ∈ Finset.range n, slice (p i) j := by
  simp [slice,stripe,map_sum]

private theorem write (h : Bound (axis 1) P (↑(6:ℕ))) :
    P = ∑ i ∈ Finset.range 7, along (slice P i)*y K^i := by
  apply slice_ext
  intro j
  rw [slices]
  by_cases h₁ : j < 7
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr h₁),slice_along_term,ite_eq_left rfl]
    intro b _ hb
    rw [slice_along_term,ite_eq_right hb]
  rw [h.slice_zero (by omega)]
  symm
  exact Finset.sum_eq_zero fun i hi => by rw [slice_along_term,ite_eq_right
    (by have := Finset.mem_range.mp hi; omega)]

private theorem powers (u : Polynomial K) (n j : ℕ) :
    slice ((y K+along u)^n) j = ↑(n.choose j)*u^(n-j) := by
  rw [add_pow,slices]
  have he (i : ℕ) :
      slice (y K^i*along u^(n-i)*(↑(n.choose i):Plane K)) j =
        if i = j then ↑(n.choose i)*u^(n-i) else 0 := by
    rw [mul_comm _ (↑(n.choose i):Plane K),slice_nat,mul_comm (y K^i),← map_pow,slice_along_term]
    split <;> simp
  by_cases hj : j ≤ n
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)),he,ite_eq_left rfl]
    intro b _ hb
    rw [he,ite_eq_right hb]
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]
  exact Finset.sum_eq_zero fun i hi => by rw [he,ite_eq_right
    (by have := Finset.mem_range.mp hi; omega)]

private theorem translate (h : Bound (axis 1) P (↑(6:ℕ))) (u : Polynomial K) (j : ℕ) :
    slice (translateY u P) j = ∑ i ∈ Finset.range 7, slice P i*(↑(i.choose j)*u^(i-j)) := by
  conv_lhs => rw [write h,translateY,map_sum,slices]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_mul,map_pow,subst_y,subst_along,slice_along_mul,powers]

theorem depress (h : Bound (axis 1) P (↑(6:ℕ))) (u : Polynomial K) :
    pair (translateY u P) = pair P ∧ triple (translateY u P) = triple P := by
  have hh := translate h u
  simp only [pair,triple,h.translateY_top u,hh 5,hh 4,hh 3]
  norm_num [Finset.sum_range_succ,Nat.choose]
  constructor <;> ring

private theorem shift_along (b : K) (p : Polynomial K) :
    shift b (along p) = along (p.comp (Polynomial.X+Polynomial.C b)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.add_comp,map_add]
  | monomial i c =>
    simp [shift,← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.pow_comp]

theorem shift_x (h : Bound (axis 1) P (↑(6:ℕ))) (b : K) (j : ℕ) :
    slice (shift b P) j = (slice P j).comp (Polynomial.X+Polynomial.C b) := by
  rw [write h,map_sum,slices,slices]
  simp only [map_mul,map_pow,shift_along,show ∀ b : K, shift b (y K) = y K from fun _ => subst_y _ _,
    slice_along_term,Polynomial.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp

end J2.Fourteen360
