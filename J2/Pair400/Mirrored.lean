module

public import J2.Pair400.Band

/-! # 重排后对称行的精确幂次和边界常数 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open MvPolynomial TwoRoots
variable {L : Type*} [Field L] {φ : K →+* L} {u v τ : L} {A : ℤ}

theorem sum_slice {I : Type*} (s : Finset I) (F : I → Plane K) (j : ℕ) :
    slice (∑ i ∈ s, F i) j = ∑ i ∈ s, slice (F i) j := by simp [slice,stripe]

theorem Band.mirror (h : Band r P) (hj : j ≤ r) :
    slice (bend r P) (2*r-j) =
      Polynomial.X^(r-j)*slice (bend r (reindex (dir 1 1) (↑(10*r:ℕ)) 1 P)) j := by
  rw [P.as_sum,map_sum,map_sum,map_sum,sum_slice,sum_slice,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := h.terms hi
  rw [reindex_monomial,bend_mono,bend_mono,idx_left,idx_right,wt_dir,mul_one,mul_one,
    monomial_pair,monomial_pair,idx_left,idx_left,idx_right,idx_right,
    slice_scale,slice_scale,slice_xy,slice_xy]
  split_ifs with h₁ h₂
  · rw [mul_left_comm,← pow_add]
    congr 2
    omega
  · omega
  · omega
  simp

theorem Band.initial (h : Band r P) (j : ℕ) :
    (slice (bend r P) j).coeff 0 = (border P).coeff (9*r+j) := by
  rw [slice_coeff,entry,border_coeff]
  conv_lhs => rw [P.as_sum,map_sum,MvPolynomial.coeff_sum]
  conv_rhs => rw [P.as_sum,MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := h.terms hi
  have he : (i 0 = 0 ∧ 2*i 0+i 1-9*r = j) ↔ i = idx 0 (9*r+j) := by
    constructor
    · intro h
      exact exp_ext (by rw [idx_left]; omega) (by rw [idx_right]; omega)
    rintro rfl
    simp
  simp only [bend_mono,MvPolynomial.coeff_monomial,idx_eq_iff,he]

theorem Band.read (h : Band r P) (he : border P = Polynomial.C c*
    (Polynomial.X+Polynomial.C a)^r*Polynomial.X^(9*r)) (j : ℕ) :
    (slice (bend r P) j).coeff 0 = c*((Polynomial.X+Polynomial.C a)^r).coeff j := by
  rw [h.initial,he,add_comm (9*r),Polynomial.coeff_mul_X_pow,Polynomial.coeff_C_mul]

theorem Band.same_top (h : Band r P) :
    slice (bend r P) r = slice (bend r (reindex (dir 1 1) (↑(10*r:ℕ)) 1 P)) r := by
  simpa [two_mul] using h.mirror (le_refl r)

theorem Band.read_top (h : Band r P) (he : border P = Polynomial.C c*
    (Polynomial.X+Polynomial.C a)^r*Polynomial.X^(9*r)) :
    (slice (bend r P) r).coeff 0 = c := by
  rw [h.read he,Polynomial.coeff_X_add_C_pow]
  simp

theorem Band.eq_of_rows (h : Band r P) (hh : Band r Q)
    (hq : reindex (dir 1 1) (↑(10*r:ℕ)) 1 P = Q)
    (he : ∀ i, i < r → slice (bend r P) i = slice (bend r Q) i) : P = Q := by
  apply warp_inj
  rw [h.warp_eq,hh.warp_eq]
  congr 1
  apply slice_ext
  intro i
  rcases lt_trichotomy i r with hi|rfl|hi
  · exact he _ hi
  · rw [h.same_top,hq]
  by_cases hu : 2*r < i
  · rw [h.high.slice_zero (by omega),hh.high.slice_zero (by omega)]
  have hx := h.mirror (show 2*r-i ≤ r by omega)
  have hy := hh.mirror (show 2*r-i ≤ r by omega)
  rw [show 2*r-(2*r-i) = i by omega,hq] at hx
  rw [show 2*r-(2*r-i) = i by omega,← hq,h.cap.invert_twice,hq] at hy
  rw [hx,hy,he _ (by omega)]

end J2.Pair400
