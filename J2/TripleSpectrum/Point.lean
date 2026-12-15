module

public import J2.TripleSpectrum.Spectrum
public import J2.GD.Jet.Agree

/-! # The polynomial at an individual simple center and its change of parameter -/

@[expose] public section
noncomputable section
namespace J2.TripleSpectrum
open Polynomial Residue

open GD

variable {K : Type*} [Field K] {A B P Q R U V G W H : Plane K} {D L F T S : K[X]}
    {r s i j k a b n m : ℕ} {c d u v w z J : K}

def point (t : K) : Plane K →ₐ[K] K[X] :=
  MvPolynomial.aeval fun j : Fin 2 => if j = 0 then X else C t

@[simp] theorem point_x (t : K) : point t (x K) = X := by simp [point,x]
@[simp] theorem point_y (t : K) : point t (y K) = C t := by simp [point,y]
@[simp] theorem point_C (t c : K) : point t (MvPolynomial.C c) = C c := MvPolynomial.aeval_C _ _

@[simp] theorem point_vertical (t : K) (F : K[X]) : point t (vertical F) = C (F.eval t) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial i c => simp [← C_mul_X_pow_eq_monomial]

theorem point_coeff (t : K) (P : Plane K) (i : ℕ) :
    (point t P).coeff i = (coeffX P i).eval t := by
  rw [P.as_sum,map_sum,coeffX_sum,finsetSum_coeff,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro d _
  rw [monomial_vertical,map_mul,map_pow,point_x,point_vertical,coeff_mul_C,coeff_X_pow,
    coeffX_x_vertical]
  split <;> simp_all

theorem point_zero (h : border P = 1) (t : K) : (point t P).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero,point_coeff,coeffX_zero,h,eval_one]

theorem point_agree (h : x K^n ∣ P-Q) (t : K) :
    Agree n (point t P) (point t Q) := by
  obtain ⟨R,he⟩ := h
  exact ⟨_,by rw [← map_sub,he,map_mul,map_pow,point_x]⟩

theorem point_degree (h : Scaled F m P U) (hz : F.IsRoot z) :
    (point z U).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [point_coeff]
  exact (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hz).trans (h.high hi)))

theorem cube_match [CharZero K] (hs : S.eval 0 = 1) (ht : T.eval 0 = 1)
    (he : Agree n (S^3) (T^3)) : Agree n S T := by
  apply (xpow_cancel (f := S^2+S*T+T^2) (by norm_num [hs,ht])).mp
  rwa [show (S^2+S*T+T^2)*(S-T) = S^3-T^3 by ring]

/-- A simultaneous change of parameter and amplitude. Its two
multipliers are reciprocal at the precision in use. -/
structure Change (D L : K[X]) : Prop where
  unit : D.eval 0 = 1
  linear : D.natDegree ≤ 1
  inverse : Agree 10 (D*L) 1

theorem change (t : K) : ∃ L, Change (1-C t*X) L := by
  refine ⟨∑ i ∈ Finset.range 10, (C t*X)^i,by simp,?_,?_⟩
  · exact (natDegree_sub_le ..).trans (max_le (by simp)
      (natDegree_mul_le.trans (by simp)))
  have h := geom_sum_mul (C t*X) 10
  unfold Agree
  convert dvd_neg.mpr (show X^10 ∣ (C t*X)^10 by rw [mul_pow]; exact dvd_mul_left _ _) using 1
  linear_combination -h

end J2.TripleSpectrum
