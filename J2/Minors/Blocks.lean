module

public import J2.Hankel.Bound
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Nonzero determinant coefficients of sums come from complementary minors -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel

variable {K : Type*} [Field K] {h i j k N : ℕ}
    {A B : Matrix (Fin h) (Fin h) K[X]}

private theorem rows (ha : (A+B).det.coeff i ≠ 0) :
    ∃ u : Finset (Fin h),
      (Matrix.of fun r s => if r ∈ u then A r s else B r s).det.coeff i ≠ 0 := by
  classical
  have e : (A+B).det = ∑ s : Finset (Fin h), (Matrix.of (s.piecewise A B)).det :=
    detRowAlternating.toMultilinearMap.map_add_univ A B
  rw [e,finsetSum_coeff] at ha
  obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  refine ⟨u,?_⟩
  have he : (Matrix.of fun r s => if r ∈ u then A r s else B r s) =
      Matrix.of (u.piecewise A B) := by
    ext r s : 2
    by_cases hr : r ∈ u <;> simp [Finset.piecewise,hr]
  rwa [he]

private def masked (A B : Matrix (Fin h) (Fin h) K[X]) (u v : Finset (Fin h)) :=
  Matrix.of fun r s =>
    if s ∈ v then (if r ∈ u then A r s else 0)
    else (if r ∈ u then 0 else B r s)

private theorem mask (ha : (A+B).det.coeff i ≠ 0) :
    ∃ u v, (masked A B u v).det.coeff i ≠ 0 := by
  obtain ⟨u,hu⟩ := rows ha
  let D := Matrix.of fun s r => if r ∈ u then A r s else 0
  let G := Matrix.of fun s r => if r ∈ u then 0 else B r s
  have hd : (D+G).det.coeff i ≠ 0 := by
    have e : D+G = (Matrix.of fun r s => if r ∈ u then A r s else B r s)ᵀ := by
      ext s r : 2
      by_cases hr : r ∈ u <;> simp [hr,D,G]
    rwa [e,det_transpose]
  obtain ⟨v,hv⟩ := rows hd
  refine ⟨u,v,?_⟩
  rw [← det_transpose]
  exact hv

theorem perm_support (ha : A.det.coeff i ≠ 0) :
    ∃ σ : Equiv.Perm (Fin h), (∀ r, A (σ r) r ≠ 0) ∧
      (A.submatrix σ id).det.coeff i ≠ 0 := by
  have hd : A.det ≠ 0 := fun e => ha (by rw [e,coeff_zero])
  rw [det_apply'] at hd
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨σ,fun r => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) r
    (Finset.mem_univ r),?_⟩
  rw [det_permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simpa [e]

private theorem blocks {u v : Finset (Fin h)} (ha : (masked A B u v).det.coeff i ≠ 0) :
    ∃ (p q : ℕ) (r s : Fin p → Fin h) (t w : Fin q → Fin h),
      p+q = h ∧ ((A.submatrix r s).det * (B.submatrix t w).det).coeff i ≠ 0 := by
  obtain ⟨σ,hσ,hs⟩ := perm_support ha
  have hw (j) : σ j ∈ u ↔ j ∈ v := by
    specialize hσ j
    by_cases a : σ j ∈ u <;> by_cases b : j ∈ v <;> simp [masked,a,b] at hσ ⊢
  let p := Fintype.card {i // i ∈ v}
  let q := Fintype.card {i // i ∉ v}
  let f : Fin p ≃ {i // i ∈ v} := (Fintype.equivFin _).symm
  let g : Fin q ≃ {i // i ∉ v} := (Fintype.equivFin _).symm
  let e := (Equiv.sumCongr f g).trans (Equiv.sumCompl (· ∈ v))
  let s : Fin p → Fin h := fun j => (f j).val
  let w : Fin q → Fin h := fun j => (g j).val
  let D := (masked A B u v).submatrix σ id
  have eq : D.submatrix e e = fromBlocks (A.submatrix (σ ∘ s) s) 0 0
      (B.submatrix (σ ∘ w) w) := by
    have hf (j) : s j ∈ v := (f j).property
    have hg (j) : w j ∉ v := (g j).property
    have l (j) : e (.inl j) = s j := rfl
    have r (j) : e (.inr j) = w j := rfl
    ext (a|a) (b|b) : 2 <;> simp [D,masked,l,r,hw,hf,hg]
  refine ⟨p,q,σ ∘ s,s,σ ∘ w,w,?_,?_⟩
  · simpa using Fintype.card_congr e
  · rw [← det_fromBlocks_zero₂₁ _ 0 _,← eq,det_submatrix_equiv_self]
    exact hs

/-- A coefficient of a determinant of a sum is witnessed by two minors
whose orders and coefficient indices add up. The empty minor has determinant 1. -/
theorem split (ha : (A+B).det.coeff i ≠ 0) :
    ∃ (p q j k : ℕ) (r s : Fin p → Fin h) (t w : Fin q → Fin h),
      p+q = h ∧ j+k = i ∧ (A.submatrix r s).det.coeff j ≠ 0 ∧
      (B.submatrix t w).det.coeff k ≠ 0 := by
  obtain ⟨u,v,hv⟩ := mask ha
  obtain ⟨p,q,r,s,t,w,hpq,hn⟩ := blocks hv
  rw [coeff_mul] at hn
  obtain ⟨⟨j,k⟩,hjk,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact ⟨p,q,j,k,r,s,t,w,hpq,Finset.mem_antidiagonal.mp hjk,
    left_ne_zero_of_mul hne,right_ne_zero_of_mul hne⟩

theorem coeff_congr (hAB : ∀ r s, X^N ∣ A r s-B r s) (hi : i < N) :
    A.det.coeff i = B.det.coeff i := by
  let π := Ideal.Quotient.mk (Ideal.span ({X^N} : Set K[X]))
  have he : π.mapMatrix A = π.mapMatrix B := by
    ext r s
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hAB r s))
  have hd : π A.det = π B.det := by rw [RingHom.map_det,he,← RingHom.map_det]
  have hdiv : X^N ∣ A.det-B.det := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hd)
  simpa only [coeff_sub,sub_eq_zero] using X_pow_dvd_iff.mp hdiv _ hi

end J2.Minors
