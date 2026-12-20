module

public import J2.RationalMinors.Initial
public import J2.RationalMinors.PowerCrossing
import J2.Minors.Anti

/-! # A fourth principal minor separates the light double root -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.SixTen
open Polynomial Residue Poles Minors

variable {K : Type*} [Field K] {M : ℕ → K[X]} {h i j m k : ℕ}
    {P Q H R S U V B G : Plane K} {z J a b v : K} {f : K[X]}

structure Bounds (M : ℕ → K[X]) : Prop where
  cap : RationalMinors.Cap 75 325 5 10 512 6 M
  early : ∀ {i j : ℕ}, i < 15 → j ≤ 12 → 5*i < 4*(13+j) → (M j).coeff i = 0

namespace Bounds

theorem small (t : Bounds M) (hi : i ≤ 15) (hj : j ≤ 6) (hc : 30+2*(j+1) < 3*i)
    (hv : ∀ k, k ≤ 12 → X^i ∣ M k) : (M j).coeff i = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let H := Matrix.of fun a b : Fin (j+1) => (M (a.val+b.val)).coeff i
    have hz : H.det = 0 := by
      apply RationalMinors.Cap.leading t.cap (h := j+1) (i := i) (n := (j+1)*10+(j+1)*(j+1)*5-(j+1)*i)
        (by omega) (by omega) _ (by omega) _ hv
      · exact lt_of_le_of_lt (Nat.mul_le_mul (show j+1 ≤ 7 by omega) hi) (by decide)
      · have he := Nat.mul_lt_mul_of_pos_left hc (Nat.succ_pos j)
        have hh : 0 < (j+1)*(j+1) := Nat.mul_pos (by omega) (by omega)
        rw [Nat.mul_add,Nat.mul_left_comm (j+1) 2,Nat.mul_left_comm (j+1) 3] at he
        omega
    have ht : (H.submatrix id Fin.revPerm).IsLowerTriangular := by
      intro a b hab
      change (M (a.val+(Fin.rev b).val)).coeff i = 0
      rw [Fin.val_rev]
      change a.val < b.val at hab
      exact ih _ (by omega) (by omega) (by omega)
    by_contra hn
    have he := Matrix.det_permute' Fin.revPerm H
    rw [hz,mul_zero,Matrix.det_of_isLowerTriangular _ ht] at he
    refine Finset.prod_ne_zero_iff.mpr ?_ he
    intro a _
    change (M (a.val+(Fin.rev a).val)).coeff i ≠ 0
    rwa [Fin.val_rev,show a.val+(j+1-(a.val+1)) = j by omega]

theorem no_pivot (t : Bounds M) (hx : (M 2).coeff 12 = 0) : (M 6).coeff 15 = 0 := by
  apply t.small (by decide) (by decide) (by decide)
  suffices ∀ i ≤ 15, ∀ k ≤ 12, X^i ∣ M k from this 15 le_rfl
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi k hk
    have hv := ih (by omega)
    apply X_pow_dvd_iff.mpr
    intro j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|hj
    · by_cases ha : 5*j < 4*(13+k)
      · exact t.early (by omega) hk ha
      by_cases he : j = 12 ∧ k = 2
      · rw [he.1,he.2,hx]
      have : 11 ≤ j := by omega
      have hu : j ≤ 14 := by omega
      exact t.small (by omega) (by omega) (by interval_cases j <;> omega) hv
    exact X_pow_dvd_iff.mp (hv k hk) _ hj

end Bounds

namespace Bounds

private def colOrder (b : Fin 4) : ℕ := 10+min b.val 2

private def perm : Equiv.Perm (Fin 4) :=
  ⟨![2,1,0,3],![2,1,0,3],by intro a; fin_cases a <;> rfl,by intro a; fin_cases a <;> rfl⟩

theorem fourth (t : Bounds M) : (M 6).coeff 15 = 0 := by
  by_cases hx : (M 2).coeff 12 = 0
  · exact t.no_pivot hx
  let A := Matrix.of fun a b : Fin 4 => (M (a.val+b.val)).coeff (a.val+colOrder b)
  have hs (a b : Fin 4) : At (a.val+colOrder b) (principal M 4 a b) (A a b) := by
    have hd : X^(a.val+colOrder b) ∣ M (a.val+b.val) := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      unfold colOrder at hi
      exact t.early (by omega) (by omega) (by omega)
    obtain ⟨g,hg⟩ := hd
    refine ⟨g,hg,?_⟩
    change g.eval 0 = (M (a.val+b.val)).coeff (a.val+colOrder b)
    rw [hg,← coeff_zero_eq_eval_zero]
    simpa only [zero_add] using (coeff_X_pow_mul g (a.val+colOrder b) 0).symm
  have hd := At.det (A := principal M 4) (G := A) (r := Fin.val) (s := colOrder) hs
  rw [show (∑ a : Fin 4, a.val)+(∑ b : Fin 4, colOrder b) = 51 by decide] at hd
  have hz : A.det = 0 := by
    rw [← hd.coeff]
    refine t.cap (n := 69) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    obtain ⟨g,hg,_⟩ := hd
    exact ⟨g,hg⟩
  have hu : (A.submatrix id perm).IsLowerTriangular := by
    intro a b hab
    change (M (a.val+(perm b).val)).coeff (a.val+colOrder (perm b)) = 0
    have hv : ∀ i j : Fin 4, i < j → i.val+colOrder (perm j) < 15 ∧
        5*(i.val+colOrder (perm j)) < 4*(13+(i.val+(perm j).val)) := by decide
    exact t.early (hv a b hab).1 (by omega) (hv a b hab).2
  have he := Matrix.det_permute' perm A
  rw [hz,mul_zero,Matrix.det_of_isLowerTriangular _ hu] at he
  by_contra hn
  refine Finset.prod_ne_zero_iff.mpr ?_ he
  intro a _
  fin_cases a
  · exact hx
  · exact hx
  · exact hx
  · exact hn

end Bounds

end J2.FourHundred.SixTen
