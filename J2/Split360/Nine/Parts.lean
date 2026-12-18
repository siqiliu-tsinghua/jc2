module

public import J2.Split360.Nine.Chart

/-! # Splitting the root coefficients at a horizontal centre -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem top_pad (hd : x K^N ∣ P-Q) (m : ℕ) : y K^N ∣ topY m P-topY m Q := by
  rw [topY,topY,← map_sub,(P-Q).as_sum,map_sum]
  apply Finset.dvd_sum
  intro d h
  rw [reindex_term]
  apply dvd_mul_of_dvd_right
  apply dvd_mul_of_dvd_right
  apply pow_dvd_pow
  by_contra! hi
  have hh := x_dvd_entry hd hi (d 1)
  rw [entry,idx_eta] at hh
  exact MvPolynomial.mem_support_iff.mp h hh

theorem row_pad (hd : y K^N ∣ P-Q) (i : ℕ) : X^N ∣ coeffX P i-coeffX Q i := by
  obtain ⟨U,hu⟩ := hd
  rw [← coeffX_sub,hu,← vertical_X,← map_pow,coeffX_vertical_mul]
  exact dvd_mul_right ..

/-- Coefficient number i in the m-th root at the top of degree n. -/
def term (m n : ℕ) (P : Plane K) (i : ℕ) := coeffX (root m (topY n P) 18) i

theorem term_zero (h : MonicY P n) (m : ℕ) : term m n P 0=1 := by
  rw [term,coeffX_zero,root_border (top_border h)]

theorem term_degree (h : Bound (dir 1 1) P ↑n) (m i : ℕ) :
    (term m n P i).natDegree ≤ i := root_degree h m i

theorem term_center (h : Bound (axis 1) P ↑n) (m i : ℕ) (z : K) :
    (term m n P i).comp (X+C z)=term m n (translateX z P) i := by
  rw [term,← coeffX_center,root_map,top_center h,term]

theorem term_pad (hd : x K^N ∣ P-Q) (m n i : ℕ) :
    X^N ∣ term m n P i-term m n Q i := row_pad (root_congr (top_pad hd n) m 18) i

theorem term_mul [CharZero K] (hm : 0<m) (hp : MonicY P n) (hq : MonicY Q k)
    (hi : i < 18) :
    term m (n+k) (P*Q) i =
      ∑ j ∈ Finset.range (i+1), term m n P j * term m k Q (i-j) := by
  rw [term,top_mul hp.bound hq.bound,
    coeffX_eq (root_mul hm (top_border hp) (top_border hq) 18) hi,coeffX_mul]
  rfl

theorem term_zoom (hp : MonicY P n) (hq : MonicY Q n) (h : zoom 1 2 P=x K^n*Q) (m i : ℕ) :
    expand K 2 (term m n P i)=X^i*term m n Q i := root_zoom hp.bound hq.bound h m i

end J2.Split360.Nine
