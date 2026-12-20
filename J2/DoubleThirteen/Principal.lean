module

public import J2.Minors.RankOne

/-! # Four initial residues from three principal determinants -/

@[expose] public section
noncomputable section
namespace J2.DoubleThirteen
open Polynomial Residue
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L F D A W C₀ : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

open Minors Matrix

variable {M : ℕ → K[X]}

theorem first_failure (hd : principalDet M (n+1) = 0)
    (hp : ∀ j < n, M j = 0) : M n = 0 := by
  let A := block M (Fin.val : Fin (n+1) → ℕ) Fin.val
  have ht : (A.submatrix id Fin.revPerm).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    change M (i.val+(Fin.rev j).val) = 0
    rw [Fin.val_rev]
    exact hp _ (by omega)
  have hv := Matrix.det_permute' Fin.revPerm A
  change A.det = 0 at hd
  rw [hd,mul_zero,det_of_isLowerTriangular _ ht] at hv
  by_contra hn
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => by
    change M (i.val+(Fin.rev i).val) ≠ 0
    rw [Fin.val_rev,show i.val+(n+1-(i.val+1)) = n by omega]
    exact hn) hv

theorem progression (hh : ∀ n, 2 ≤ n → n ≤ 4 → principalDet M n = 0)
    (h₀ : M 0 ≠ 0) (h₁ : M 1 = M 0*f) (hj : j ≤ 4) : M j = M 0*f^j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _|_|n
    · simp
    · simpa using h₁
    have he := principal_identity (M := M) (t := f) (n := n+1) (fun i hi => ih i hi (by omega))
    rw [hh _ (by omega) hj,mul_zero] at he
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he.symm).resolve_left h₀))

theorem four (hh : ∀ n, 2 ≤ n → n ≤ 4 → (principalDet M n).coeff 0 = 0) :
    ∃ a b : K, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i ≤ 3, a*(M (i+1)).coeff 0-b*(M i).coeff 0 = 0 := by
  let μ : ℕ → K[X] := fun j => C ((M j).coeff 0)
  have hz (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 4) : principalDet μ n = 0 := by
    let ρ : K[X] →+* K[X] := C.comp constantCoeff
    have he : ρ (principalDet M n) = 0 := by
      simp [ρ,hh n hn hn']
    rw [principalDet,RingHom.map_det] at he
    exact he
  by_cases hm : (M 0).coeff 0 = 0
  · have he (j : ℕ) (hj : j ≤ 3) : μ j = 0 := by
      induction j using Nat.strong_induction_on with
      | h j ih =>
        by_cases hj' : j = 0
        · simp [μ,hj',hm]
        exact first_failure (hz _ (by omega) (by omega)) (fun i hi => ih i hi (by omega))
    refine ⟨0,1,.inr one_ne_zero,fun i hi => ?_⟩
    simp [(C_eq_zero.mp (he i hi))]
  let u := (M 1).coeff 0 / (M 0).coeff 0
  have h₀ : μ 0 ≠ 0 := C_ne_zero.mpr hm
  have h₁ : μ 1 = μ 0*C u := by
    dsimp [μ,u]
    rw [← map_mul,mul_div_cancel₀ _ hm]
  refine ⟨1,u,.inl one_ne_zero,fun i hi => ?_⟩
  apply C_injective
  rw [map_zero C,map_sub,map_mul C,map_mul C,map_one,one_mul]
  change μ (i+1)-C u*μ i = 0
  rw [progression hz h₀ h₁ (by omega : i+1 ≤ 4),progression hz h₀ h₁ (by omega : i ≤ 4),
    pow_succ]
  ring

end J2.DoubleThirteen
