module

public import J2.Conjugate.Divide

/-! # Extracting the three low coefficients of the conjugate chart -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Conjugate
open Eleven

variable {K : Type*} [Field K] {P Q R U V W : Plane K} {n m l k i j : ℕ}
  {d e : Exponent} {J c z : K} {f : Polynomial K} {A S Z : Polynomial K}

theorem den_low (c : K) (m : ℕ) (P : Plane K) (hi : i < 2) :
    slice (den c^m*P) i = slice P i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_assoc,show den c*(den c^m*P) =
        den c^m*P-MvPolynomial.C c*(x K*(y K^2*(den c^m*P))) by rw [den]; ring,
      slice_sub,slice_scale,slice_x_mul]
    have hh : slice (y K^2*(den c^m*P)) i = 0 := by
      rw [slice_mul,Finset.sum_eq_zero]
      intro j hj
      rw [slice_y_pow,ite_eq_right (by have := Finset.mem_range.mp hj; omega),zero_mul]
    rw [hh,mul_zero,mul_zero,sub_zero]
    exact ih

theorem den_second (c : K) (m : ℕ) (P : Plane K) :
    slice (den c^m*P) 2 = slice P 2-(m:Polynomial K)*C c*X*slice P 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_assoc,show den c*(den c^m*P) =
        den c^m*P-MvPolynomial.C c*(x K*(y K^2*(den c^m*P))) by rw [den]; ring,
      slice_sub,slice_scale,slice_x_mul,slice_pad _ 2 0,den_low _ _ _ (by decide : 0 < 2),ih]
    push_cast
    ring

theorem block_low (c a : K) (d : Exponent) (hi : i < 2) :
    slice (block c a d) i = coeffX (direct 3 (MvPolynomial.monomial d a)) i := by
  rw [block,mul_comm,den_low _ _ _ hi,slice_scale,slice_xy,direct_term,read_term]
  simp [eq_comm]

theorem block_next (c a : K) (hd : 33 ≤ 4*d 0+d 1) :
    slice (block c a d) 2+18*C c*X*slice (block c a d) 0 =
      coeffX (direct 3 (MvPolynomial.monomial d a)) 2+
      correction c (coeffX (direct 3 (MvPolynomial.monomial d a)) 0) := by
  rw [block,mul_comm,den_second,den_low _ _ _ (by decide),slice_scale,slice_xy,
    slice_scale,slice_xy,direct_term,read_term,read_term]
  by_cases hh : height 3 d = 0
  · have he : (36-(2*d 0+d 1):ℕ) = 3+2*d 0 := by unfold height at hh; omega
    simp only [hh,he,correction,GD.radial,derivative_C_mul,ite_true,ite_false,
      show (0:ℕ) ≠ 2 by decide,show (2:ℕ) ≠ 0 by decide]
    push_cast
    have hx := scaled_derivative_pow (X:Polynomial K) (d 0)
    rw [derivative_X,mul_one] at hx
    linear_combination 2*C c*X*C a*hx
  simp [hh,Ne.symm hh,correction,GD.radial,eq_comm]

theorem sum_slice {ι : Type} (s : Finset ι) (F : ι → Plane K) (i : ℕ) :
    slice (∑ d ∈ s, F d) i = ∑ d ∈ s, slice (F d) i := by
  simp [slice,stripe]

theorem Chart.fit {H : Plane K} (h : Chart c H P W) (hl : Bound (inward 1 4) P (-33)) :
    Fit c P W := by
  have small (i : ℕ) (hi : i < 2) :
      slice W i = coeffX (direct 3 P) i := by
    conv_rhs => rw [P.as_sum,map_sum,coeffX_sum]
    rw [← den_low c 18 W hi,h.turn,series,sum_slice]
    exact Finset.sum_congr rfl (fun d _ => block_low c (P.coeff d) d hi)
  refine ⟨h.bound,small _ (by decide),small _ (by decide),?_⟩
  have he : slice W 2 = slice (series c P) 2+18*C c*X*slice (series c P) 0 := by
    rw [← h.turn,den_second,den_low _ _ _ (by decide)]
    push_cast
    ring
  rw [he]
  conv_rhs => rw [P.as_sum,map_sum,coeffX_sum,coeffX_sum]
  have hc {ι : Type} (s : Finset ι) (F : ι → Polynomial K) :
      correction c (∑ d ∈ s, F d) = ∑ d ∈ s, correction c (F d) := by
    simp only [correction,GD.radial,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [series,sum_slice,sum_slice,Finset.mul_sum,← Finset.sum_add_distrib,hc,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have := hl d hd
  rw [wt_inward] at this
  exact block_next _ _ (by omega)

end J2.Conjugate
