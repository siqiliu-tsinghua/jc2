module

public import J2.TwinCubic.Symmetry
public import J2.TwinCubic.Balance

/-! # The cubic of the remaining three simple roots prevents cancellation -/

@[expose] public section
noncomputable section
namespace J2.TwinCubic
open Polynomial Poles TwoRoots

variable {K : Type*} [Field K] [CharZero K]
    {a b c d e p q r s t u v w z x y J : K}
    {M G H S f : K[X]}

theorem normalized (hm : M.natDegree ≤ 3) (hg : G.natDegree ≤ 3)
    (h : C t*balance 15 1 9 M G = (1-X)^6)
    (hj : J ≠ 0) (hp : TripleLaw J p r)
    (hq : ∀ z, M.coeff 3 = z*M.coeff 0 → TripleLaw J (z*p) (-r)) : False := by
  have hu (i : ℕ) (hi : 3 < i) := coeff_eq_zero_of_natDegree_lt (hm.trans_lt hi)
  have hv (i : ℕ) (hi : 3 < i) := coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)
  have h₀ := read_balance h 0
  norm_num at h₀
  let F (i : ℕ) := 15*t*G.coeff 0*M.coeff i
  let L (i : ℕ) := 15*t*M.coeff 0*G.coeff i
  have he : M.coeff 3 = F 3*M.coeff 0 := by
    dsimp [F]
    linear_combination -M.coeff 3*h₀
  have e (i j : ℕ) : F i*L j = 15*t*M.coeff i*G.coeff j := by
    dsimp [F,L]
    linear_combination 15*t*M.coeff i*G.coeff j*h₀
  apply rows (a := F 1) (b := F 2) (u := L 1) (v := L 2) (w := L 3) hj hp (hq _ he)
  · have h₁ := read_balance h 1
    norm_num [Finset.sum_range_succ,Nat.choose] at h₁
    dsimp [F,L]
    linear_combination 15*h₁
  · have h₂ := read_balance h 2
    norm_num [Finset.sum_range_succ,Nat.choose] at h₂
    rw [mul_assoc 5,e]
    dsimp [F,L]
    linear_combination 15*h₂
  · have h₃ := read_balance h 3
    norm_num [Finset.sum_range_succ,Nat.choose] at h₃
    rw [mul_assoc 4,e,mul_assoc 4 (F 1),e]
    dsimp [F,L]
    linear_combination 15*h₃
  · have h₄ := read_balance h 4
    norm_num [Finset.sum_range_succ,Nat.choose,hu 4 (by decide),hv 4 (by decide)] at h₄
    rw [mul_assoc 3,e,mul_assoc 5,e,mul_assoc 13,e]
    linear_combination 15*h₄
  · have h₅ := read_balance h 5
    norm_num [Finset.sum_range_succ,Nat.choose,hu 4 (by decide),hv 4 (by decide),
      hu 5 (by decide),hv 5 (by decide)] at h₅
    rw [mul_assoc (-6),e,mul_assoc 14,e]
    linear_combination 15*h₅
  have h₆ := read_balance h 6
  norm_num [Finset.sum_range_succ,Nat.choose,hu 4 (by decide),hv 4 (by decide),
    hu 5 (by decide),hv 5 (by decide),hu 6 (by decide),hv 6 (by decide)] at h₆
  rw [e]
  linear_combination -h₆

theorem obstruction (hm : M.natDegree = 3) (hg : G.natDegree = 3)
    (h : reduced 15 1 9 ((X-C a)*(X-C b)) M G = 1) (hj : J ≠ 0)
    (hp : TripleLaw J ((a-b)^3*M.eval a) r)
    (hq : TripleLaw J ((b-a)^3*M.eval b) (-r)) : False := by
  have hh := transport hm.le hg.le rfl h
  rw [← map_sub] at hh
  apply normalized (binary.degree a b hm.le) (binary.degree a b hg.le) hh hj hp
  intro z hz
  rw [binary.top a b hm.le,binary.bottom] at hz
  rw [show z*((a-b)^3*M.eval a) = (b-a)^3*M.eval b by
    linear_combination -(a-b)^3*hz]
  exact hq

end J2.TwinCubic
