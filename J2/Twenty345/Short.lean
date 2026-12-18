module

public import J2.Twenty345.Gap

/-! # A short sequence with vanishing principal Hankel minors -/

@[expose] public section
noncomputable section
namespace J2.Twenty345
open Polynomial IsLocalRing ClockReduction TwoFiftyFive.Triple
open scoped Classical

open Minors Poles Matrix
variable {K : Type*} [Field K] {l : ℕ → K} {t : K} {n : ℕ}

theorem initial_step (hz : ∀ j < n, l j = 0) (hd : (hank l (n+1)).det = 0) : l n = 0 := by
  let D := (hank l (n+1)).submatrix id Fin.revPerm
  have ht : D.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    change l (i.val+(Fin.rev j).val) = 0
    rw [Fin.val_rev]
    exact hz _ (by omega)
  have hs : D.det = 0 := by rw [show D = _ from rfl,det_permute',hd,mul_zero]
  rw [det_of_isLowerTriangular _ ht] at hs
  by_contra hn
  refine Finset.prod_ne_zero_iff.mpr ?_ hs
  intro i _
  change l (i.val+(Fin.rev i).val) ≠ 0
  rw [Fin.val_rev,show i.val+(n+1-(i.val+1)) = n by omega]
  exact hn

theorem ratio_step (ha : l 0 ≠ 0) (hz : ∀ j < n+1, l j = l 0*t^j)
    (hd : (hank l (n+1)).det = 0) : l (n+1) = l 0*t^(n+1) := by
  let M (j : ℕ) := (X:K[X])*C (l j)
  have he : principalDet M (n+1) = 0 := by
    have eq : principal M (n+1) = (X:K[X]) • C.mapMatrix (hank l (n+1)) := by
      exact Matrix.ext fun _ _ => rfl
    change (principal M (n+1)).det = _
    rw [eq,det_smul,← RingHom.map_det,hd,map_zero,mul_zero]
  have hp (j) (hj : j < n+1) : M j = M 0*C t^j := by
    simp only [M,hz j hj,map_mul,map_pow,mul_assoc]
  have hh := principal_step (i := 1) (k := 0) (mul_ne_zero X_ne_zero (C_ne_zero.mpr ha))
    hp (by rw [he,natDegree_zero];omega) (by rw [pow_one];exact dvd_mul_right _ _)
    (by simp)
  simp only [M,mul_assoc,← map_pow,← map_mul,mul_right_inj' X_ne_zero] at hh
  exact C_injective hh

def Short (l : ℕ → K) := ∀ n, 2 ≤ n → n ≤ 4 → (hank l n).det = 0

theorem Short.start (h : Short l) (hz : l 0 = 0) : ∀ j < 4, l j = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _|j
    · exact hz
    exact initial_step (fun i hi => ih i hi (by omega)) (h _ (by omega) (by omega))

theorem Short.ratio (h : Short l) (ha : l 0 ≠ 0) :
    ∃ t, ∀ j ≤ 4, l j = l 0*t^j := by
  refine ⟨l 1/l 0,?_⟩
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _|j
    · simp
    by_cases he : j = 0
    · simp [he,mul_div_cancel₀ _ ha]
    exact ratio_step ha (fun i hi => ih i hi (by omega)) (h _ (by omega) hj)

end J2.Twenty345
