module

public import J2.TwentyFour396.Translated
import J2.Quintic.Shift
import J2.Coefficients.Cone
import J2.TwoRoots.Degree
import J2.Residue.Reverse

/-! # Upper six coefficients of the translated reciprocal polynomial -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial

variable {K : Type*} [Field K] {P Q : Plane K} {L : K[X]} {i j : ℕ}

theorem binomial_coeff (L : K[X]) (m j : ℕ) :
    coeffX ((x K+vertical L)^m) j = L^(m-j)*(m.choose j : K[X]) := by
  rw [add_pow,coeffX_sum]
  have ht (i : ℕ) : x K^i*vertical L^(m-i)*(m.choose i : Plane K) =
      x K^i*vertical (L^(m-i)*(m.choose i : K[X])) := by
    rw [map_mul,map_pow,map_natCast,mul_assoc]
  simp only [ht,coeffX_x_vertical,Finset.sum_ite_eq,Finset.mem_range]
  split
  · rfl
  rename_i hn
  rw [Nat.choose_eq_zero_of_lt (by omega : m < j),Nat.cast_zero,mul_zero]

def upper (L : K[X]) (p : ℕ → K[X]) (j : ℕ) :=
  ∑ i ∈ Finset.range 10, L^(i-j)*(i.choose j : K[X])*p (9-i)

theorem translated_row (hp : Bound (dir 1 0) P 9) (L : K[X]) (j : ℕ) :
    coeffX (translated L P) j = upper L (coeffX P) j := by
  have hr : Bound (axis 0) (reindex (dir 1 0) 9 1 P) (↑(9:ℕ)) := hp.invert_level
  rw [translated,hr.expand_x,map_sum,coeffX_sum,upper]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [map_mul,map_pow,subst_x,subst_vertical,coeffX_mul_vertical,binomial_coeff]
  congr 1
  ext k
  rw [coeffX_coeff,coeffX_coeff]
  exact hp.reindex_entry (by omega)

theorem upper_bound (hp : Bound (dir 1 0) P 9) (hd : x K^6 ∣ P-Q^3)
    (ht : Bound (dir 0 1) (translated L P) 6) (hj : 4 ≤ j) :
    (upper L (coeffX (Q^3)) j).natDegree ≤ 6 := by
  have he : upper L (coeffX (Q^3)) j = coeffX (translated L P) j := by
    rw [translated_row hp]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : i < j
    · rw [Nat.choose_eq_zero_of_lt hh,Nat.cast_zero,mul_zero,zero_mul,zero_mul]
    rw [coeffX_eq hd (by omega : 9-i < 6)]
  rw [he]
  exact ht.coeffX_le (by decide) (by omega)

end J2.TwentyFour396
