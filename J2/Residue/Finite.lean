module

public import J2.Residue.Directional

/-!
# No finite pole at a light zero of the leading coefficient

For a constant Jacobian pair use the direction (-1,m) after translating
the point to zero. A zero of order l < m in the top row costs at most
l/m in the residue estimate. Integrality eliminates this loss.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2

variable {K : Type*} [Field K] {P Q R : Plane K} {m : ℕ} {A : Polynomial K} {z : K}

theorem translateX_along (z : K) (A : Polynomial K) :
    translateX z (along A) = along (A.comp (Polynomial.X+Polynomial.C z)) := by
  induction A using Polynomial.induction_on' with
  | add p q h k => rw [map_add,map_add,h,k,Polynomial.add_comp,map_add]
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.C_comp,
      Polynomial.pow_comp,Polynomial.X_comp,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,
      along_C,along_X,translateX,subst_C,subst_x,map_add,along_C,along_X]

theorem slice_translateX (z : K) (P : Plane K) (j : ℕ) :
    slice (translateX z P) j = (slice P j).comp (Polynomial.X+Polynomial.C z) := by
  have hs {ι : Type} (s : Finset ι) (f : ι → Plane K) :
      slice (∑ t ∈ s, f t) j = ∑ t ∈ s, slice (f t) j := by simp [slice,stripe]
  rw [P.as_sum,map_sum,hs,hs,Polynomial.sum_comp]
  apply Finset.sum_congr rfl
  intro d _
  rw [monomial_pair,translateX,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    slice_scale,slice_scale,slice_xy,← along_X,← along_C z,← map_add,← map_pow,slice_along_term,
    Polynomial.mul_comp,Polynomial.C_comp]
  split <;> simp

theorem Bound.translateX_y {d : ℤ} (hp : Bound (axis 1) P d) (z : K) :
    Bound (axis 1) (translateX z P) d :=
  hp.subst ((bound_x _ _).add (bound_C _ _)) (bound_y _ _)

open Polynomial in
theorem Bound.finite (h : Bound (axis 1) P m) (hz : (slice P m).rootMultiplicity z < m) :
    Bound (dir (-1) m) (translateX z P)
      ((m:ℤ)*m-(slice P m).rootMultiplicity z) := by
  intro d hd
  have ht := h.translateX_y z _ hd
  rw [wt_axis] at ht
  rw [wt_dir,mul_neg_one]
  by_cases he : d 1 = m
  · have hn : (slice (translateX z P) m).coeff (d 0) ≠ 0 := by
      rw [← he,slice_coeff,entry,idx_eta]
      exact mem_support_iff.mp hd
    rw [slice_translateX] at hn
    rw [rootMultiplicity_eq_natTrailingDegree,he]
    have := natTrailingDegree_le_of_ne_zero hn
    omega
  have hl := mul_le_mul_of_nonneg_right (show (d 1:ℤ) ≤ m-1 by omega) (Int.natCast_nonneg m)
  rw [sub_mul,one_mul] at hl
  omega

open Polynomial in
theorem along_finite (A : Polynomial K) (z : K) (b : ℤ) :
    Bound (dir (-1) b) (along (A.comp (Polynomial.X+Polynomial.C z))) (-(A.rootMultiplicity z:ℤ)) := by
  intro d hd
  have ht := along_bound _ _ hd
  rw [wt_axis] at ht
  have hn : (slice (along (A.comp (Polynomial.X+Polynomial.C z))) (d 1)).coeff (d 0) ≠ 0 := by
    rw [slice_coeff,entry,idx_eta]
    exact mem_support_iff.mp hd
  rw [slice_along,ite_eq_left (by omega)] at hn
  rw [wt_dir,show d 1 = 0 by omega,Nat.cast_zero,zero_mul,add_zero,mul_neg_one,
    rootMultiplicity_eq_natTrailingDegree]
  have := natTrailingDegree_le_of_ne_zero hn
  omega

namespace Residue

open Polynomial in
theorem Fraction.finite [CharZero K] [IsAlgClosed K] {J : K} (h : Fraction P Q m A R)
    (hp : Bound (axis 1) P m) (hj : jac P Q = MvPolynomial.C J)
    (ha : slice P m ≠ 0) (hr : slice R (m-1) ≠ 0) (hz : (slice P m).rootMultiplicity z < m) :
    A.rootMultiplicity z+(slice P m).rootMultiplicity z ≤ (slice R (m-1)).rootMultiplicity z := by
  let l := (slice P m).rootMultiplicity z
  have h' : Fraction (translateX z P) (translateX z Q) m (A.comp (Polynomial.X+Polynomial.C z)) (translateX z R) := by
    obtain ⟨L,hL⟩ := h.data
    exact ⟨h.low.translateX_y z,translateX z L,by rw [← translateX_along,← map_mul,hL,map_add,map_mul]⟩
  have hJ : Source (translateX z P) (translateX z Q) 0 0 (-1) := by
    have he : jac (translateX z P) (translateX z Q) = MvPolynomial.C J := by
      rw [translateX,jac_subst,hj,subst_C,jac_y,map_add,pderiv_C,add_zero]
      simp [x]
    refine ⟨-J,?_⟩
    simp only [localJac,radial,Int.cast_zero,Nat.cast_zero,zero_mul,zero_add,map_neg]
    norm_num
    rw [← he,jac]
    ring
  have coeff (U : Plane K) (n : ℕ) (hn : slice U n ≠ 0) :
      (slice (translateX z U) n).coeff ((slice U n).rootMultiplicity z) ≠ 0 := by
    rw [slice_translateX,rootMultiplicity_eq_natTrailingDegree]
    exact fun ht => hn (comp_X_add_C_eq_zero_iff.mp (trailingCoeff_eq_zero.mp ht))
  have hm : (l:ℤ) < m := by unfold l; omega
  have hle : (m:ℤ) ≤ m*m := by
    exact le_mul_of_one_le_right (by omega) (by omega)
  have ht := h'.estimate (hp.translateX_y z) (by omega) (hp.finite hz) (by decide)
    (j := l) (by dsimp only [l]; ring) (coeff _ _ ha) (along_finite A z m) (coeff _ _ hr)
    hJ (by decide) (by simp; omega) (by norm_num; rw [sub_mul,one_mul]; omega)
  by_contra! hn
  have hh : ((slice R (m-1)).rootMultiplicity z:ℤ) ≤ A.rootMultiplicity z + (l:ℤ) - 1 := by
    unfold l; omega
  norm_num at ht
  unfold l at *
  have hbad : (0:ℤ) < 0 := by linear_combination ht + mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg m) + hm
  exact lt_irrefl _ hbad

end Residue
end J2
