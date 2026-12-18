module

public import J2.Minors.RankOne
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Condensation by bordering a nonsingular principal Hankel minor -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Matrix Polynomial

variable {R : Type*} [CommRing R] {n d : ℕ}

/-- Extend the sequence of row indices 0 through n−1 by n+j. -/
def extra (n j : ℕ) (r : Fin (n+1)) := if r.val = n then n+j else r.val

theorem extra_zero (n : ℕ) : extra n 0 = Fin.val := by
  funext i
  simp [extra]
  intro h
  exact h.symm

private def square (u : ℕ → R) (n : ℕ) :=
  Matrix.of fun i j : Fin n => u (i.val+j.val)

private def addOne (u : ℕ → R) (n a b : ℕ) :=
  Matrix.of fun i j : Fin (n+1) => u (extra n a i+extra n b j)

private theorem two (u : ℕ → R) (n : ℕ) [Invertible (square u n)] :
    let A := square u n
    let B := Matrix.of fun i : Fin n => fun j : Fin 2 => u (i.val+(n+j.val))
    let D := Matrix.of fun i j : Fin 2 => u (n+i.val+(n+j.val))
    (square u (n+2)).det = A.det * (D-Bᵀ*⅟A*B).det := by
  intro A B D
  let e : Fin n ⊕ Fin 2 ≃ Fin (n+2) := finSumFinEquiv
  have he : (square u (n+2)).submatrix e e = fromBlocks A B Bᵀ D := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;> simp [e,square,A,B,D,add_comm]
  rw [← det_submatrix_equiv_self e,he,det_fromBlocks₁₁]

private theorem one (u : ℕ → R) (n : ℕ) [Invertible (square u n)] (a b : Fin 2) :
    let A := square u n
    let B := Matrix.of fun i : Fin n => fun j : Fin 2 => u (i.val+(n+j.val))
    let D := Matrix.of fun i j : Fin 2 => u (n+i.val+(n+j.val))
    (addOne u n a.val b.val).det = A.det * (D-Bᵀ*⅟A*B) a b := by
  intro A B D
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  let U := Matrix.of fun i (j : Fin 1) => B i b
  let V := Matrix.of fun (i : Fin 1) j => B j a
  let W := Matrix.of fun _ _ : Fin 1 => D a b
  have he : (addOne u n a.val b.val).submatrix e e = fromBlocks A U V W := by
    apply Matrix.ext
    have hl (k : Fin n) : k.val ≠ n := k.isLt.ne
    rintro (i|i) (j|j) <;>
      simp [e,addOne,extra,square,U,V,W,A,B,D,hl,add_comm]
  rw [← det_submatrix_equiv_self e,he,det_fromBlocks₁₁,det_fin_one]
  simp only [Matrix.sub_apply,Matrix.mul_apply,transpose_apply,U,V,W,of_apply]

private theorem identity (u : ℕ → R) (n : ℕ) [Invertible (square u n)] :
    (square u n).det*(square u (n+2)).det =
      (addOne u n 0 0).det*(addOne u n 1 1).det -
      (addOne u n 0 1).det*(addOne u n 1 0).det := by
  have h := one u n
  have h₀ := h 0 0
  have h₁ := h 1 1
  have h₂ := h 0 1
  have h₃ := h 1 0
  simp only [Fin.val_zero,Fin.val_one] at h₀ h₁ h₂ h₃
  rw [two,h₀,h₁,h₂,h₃,det_fin_two]
  ring

variable {K : Type*} [Field K] {M : ℕ → K[X]}

theorem borders (hn : principalDet M n ≠ 0) :
    principalDet M n*principalDet M (n+2) =
      principalDet M (n+1)*(block M (extra n 1) (extra n 1)).det -
      (block M Fin.val (extra n 1)).det*(block M (extra n 1) Fin.val).det := by
  let φ := algebraMap K[X] (FractionRing K[X])
  have hi : Function.Injective φ := IsFractionRing.injective _ _
  have he : (square (φ ∘ M) n).det ≠ 0 := by
    change (φ.mapMatrix (square M n)).det ≠ 0
    rw [← RingHom.map_det,Ne,map_eq_zero_iff _ hi]
    exact hn
  let _ := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr he)
  have h := identity (φ ∘ M) n
  unfold addOne at h
  rw [extra_zero] at h
  apply hi
  simp only [principalDet,map_mul,map_sub,RingHom.map_det]
  exact h

end J2.Minors
