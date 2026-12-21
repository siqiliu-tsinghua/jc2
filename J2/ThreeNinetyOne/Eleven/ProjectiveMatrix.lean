module

public import J2.ThreeNinetyOne.Eleven.ProjectiveMass

/-! # The matrix in the noncentral directions -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good
local notation "L" => Good.linear

open IsLocalRing DoubleMinus
namespace DoublePlus

variable {K : Type*} [Field K] {O : ValuationSubring K}
  {f g h r s w : K[X]} {b c d e p q t : K} {n i j k m : ℕ}
  {F G H R S W : Polynomial (ResidueField O)} {a y z E P Q : ResidueField O}


def shift (i : ℕ) := if i < 3 then 0 else 1

def projectiveTable (i j : ℕ) : Triple :=
  let table : List (List Triple) := [
    [(0,0,0),(-1,0,0),(1,0,0),(0,-3,0),(-2,0,0)],
    [(-3,0,0),(-2,0,0),(3,0,0),(2,-1,0),(2,0,0)],
    [(0,0,0),(0,0,0),(2,0,0),(0,0,0),(0,0,0)],
    [(-1,0,0),(3,0,0),(-3,0,0),(0,1,1),(-1,-2,2)],
    [(-3,0,0),(1,0,0),(-2,0,0),(1,-1,3),(-1,1,-2)],
    [(2,0,0),(-2,0,0),(0,0,0),(0,0,0),(2,0,2)]]
  ((table[i]?.getD [])[j]?).getD (0,0,0)

def projected (B D : K) (i j : ℕ) : K :=
  render B D (shift i+shift j) (projectiveTable i j)

set_option maxHeartbeats 2500000 in
theorem projective_front :
    ∀ i ∈ Finset.range 6, ∀ j ∈ Finset.range 4,
      checkEntry 7 (shift i+shift j) 0 (frontArray i j) (projectiveTable i j) := by
  decide +kernel

set_option maxHeartbeats 3200000 in
theorem projective_last :
    ∀ i ∈ Finset.range 6,
      checkEntry 49 (shift i+1) 4 (tailArray i) (projectiveTable i 4) := by
  decide +kernel

theorem factor_eq (d : K) (i : ℕ) : factor d i = d^shift i := by
  unfold factor shift
  split <;> simp

theorem shift_le (i : ℕ) : shift i ≤ 1 := by
  unfold shift
  split <;> decide

theorem projective_system [CharP (ResidueField O) 7] [CharZero K] [IsAlgClosed K]
    {u v z : K} {U V Z : ResidueField O}
    (x : Lifted O f g h u v z F G H U V Z) (y : Chart O f g p q) :
    ∃ B D : ResidueField O, (B ≠ 0 ∨ D ≠ 0) ∧
      system 6 (projected B D) (fun i => projected B D i 4) := by
  obtain ⟨t,E,P,Q,R,hb,_,hn,hp,hr⟩ := noncentral x y
  obtain ⟨d,B,D,w,hw⟩ := hb.scale y.left y.right hn hp
  obtain ⟨hf,ha,ht⟩ := root_forms x.root x.unit x.fifth y.left y.right hr
  have he : 5*d*q⁻¹^4 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hw.nz)
    (pow_ne_zero _ (inv_ne_zero hw.ne))
  refine ⟨B,D,hw.active,specialize x y (by decide) hw.nz he ?_ ?_⟩
  · intro i hi j hj
    have hk : shift i+shift j+0 ≤ 6 := by
      have := shift_le i
      have := shift_le j
      omega
    have hu := (near_front hf hi j).red (hw.clear _ _ hk)
      (hw.entry hk (by decide) (projective_front i (Finset.mem_range.mpr hi)
        j (Finset.mem_range.mpr hj)))
    rwa [pow_zero,mul_one,pow_add,← factor_eq,← factor_eq] at hu
  intro i hi
  have hk : shift i+1+4 ≤ 6 := by have := shift_le i; omega
  have hu := (near_tail x.root y.left y.right hf ha ht hi).red (hw.clear _ _ hk)
    (hw.entry hk (by decide) (projective_last i (Finset.mem_range.mpr hi)))
  rw [factor_eq]
  convert hu using 1
  · rw [pow_succ]
    ring
  rfl

end DoublePlus

end J2.ThreeNinetyOne.Eleven
