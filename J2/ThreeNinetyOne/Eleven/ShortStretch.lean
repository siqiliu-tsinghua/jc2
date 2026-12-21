module

public import J2.ThreeNinetyOne.Eleven.ShortBlock

/-! # Exact change of scale for both responses and the mean -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

variable {ρ σ τ φ : ℕ → K}

/-- Coefficient comparison before taking any residue. -/
def Stretch (v : K) (ρ σ : ℕ → K) := ∀ i, ρ i = v^i*σ i

namespace Stretch

theorem root (hv : v ≠ 0) (w : K[X]) : Stretch v w.coeff (Good.dilate v⁻¹ w).coeff := by
  intro i
  rw [coeff_dilate,inv_pow]
  field_simp

theorem carry (hr : Stretch v ρ σ) (j i : ℕ) :
    v^j*back j ρ i = v^i*back j σ i := by
  unfold back
  split
  · rw [hr,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
  simp

theorem shift (hr : Stretch v ρ σ) (k : ℕ) : Stretch v (move k 1 v ρ) (move k 1 1 σ) := by
  intro i
  unfold move
  rw [hr i,mul_assoc _ v (back ..),← pow_one v,hr.carry]
  ring

theorem cut (hr : Stretch v ρ σ) (ht : Stretch v τ φ) (m k j : ℕ) :
    Stretch v (peel ρ m k j τ) (peel σ m k j φ) := by
  intro i
  unfold peel
  rw [ht i,ht j]
  linear_combination -(φ j * (((k+j:ℕ):K)-((m*(i-j):ℕ):K))) * hr.carry j i

theorem second (hr : Stretch v ρ σ) (hz : z = v^2*b) :
    Stretch v (low2 ρ 1 v z) (low2 σ 1 1 b) := by
  apply hr.cut _ 7 37 1
  apply hr.cut _ 7 37 0
  intro i
  unfold force2
  rw [hz,((hr.shift 1).shift 0) i]
  linear_combination (2*b*((i:K)-7))*hr.carry 2 i

theorem third (hr : Stretch v ρ σ) (hz : z = v^2*b) :
    Stretch v (low3 ρ 1 v z) (low3 σ 1 1 b) := by
  apply hr.cut _ 6 31 2
  apply hr.cut _ 6 31 1
  apply hr.cut _ 6 31 0
  have ht := (hr.shift 1).shift 0
  intro i
  dsimp only [force3]
  rw [hz,(ht.shift 0) i,ht i]
  linear_combination -24*ht.carry 1 i - 72*b*hr.carry 2 i - 144*b*((i:K)-8)*hr.carry 3 i

theorem times (hr : Stretch v ρ σ) (ht : Stretch v τ φ) :
    Stretch v (conv ρ τ) (conv σ φ) := by
  intro i
  rw [conv,conv,acc_sum,acc_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  simp only [atIndex_eq,hr j,ht (i-j)]
  rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le (by have := Finset.mem_range.mp hj; omega)]

theorem recursion (hr : Stretch v ρ σ) (k : ℕ) :
    Stretch v (meanAux ρ 1 v k) (meanAux σ 1 1 k) := by
  induction k with
  | zero => intro i; simp [meanAux]
  | succ k ih =>
    intro i
    dsimp only [meanAux]
    rw [(hr.shift 1) i,acc_sum,acc_sum,Nat.cast_zero,zero_sub,zero_sub,
      mul_sub,mul_neg,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    simp only [atIndex_eq,hr (i-j),ih j]
    rw [mul_mul_mul_comm,← pow_add,Nat.sub_add_cancel (by have := Finset.mem_range.mp hj; omega)]

theorem mean (hr : Stretch v ρ σ) (hz : z = v^2*b) :
    meanSlot ρ 1 v z = v^5*meanSlot σ 1 1 b := by
  have ht := hr.recursion 6
  have hf : Stretch v
      (fun i => conv (meanAux ρ 1 v 6) (meanAux ρ 1 v 6) i - (if i = 2 then z else ((0:ℕ):K)))
      (fun i => conv (meanAux σ 1 1 6) (meanAux σ 1 1 6) i - (if i = 2 then b else ((0:ℕ):K))) := by
    intro i
    dsimp only
    rw [(ht.times ht) i,mul_sub]
    split
    · subst i; rw [hz]
    simp
  unfold meanSlot
  apply (ht.times ((hf.times hf).times hf)).times _ 5
  intro i
  dsimp only [der]
  have hi := hf i
  dsimp only at hi
  rw [hi]
  ring

end Stretch

end Short

end J2.ThreeNinetyOne.Eleven
