module

public import J2.Univariate.Clock
public import J2.Check.Series
public import J2.Check.Substitute

/-! # Four simple roots beside the fourteenfold pole -/

@[expose] public section
noncomputable section
namespace J2.Fourteen345
open Polynomial Check

structure Light {K : Type*} [Field K] (A B : K[X]) : Prop where
  deg : A.natDegree = 4
  low : B.natDegree ≤ 11
  base : A.coeff 0 = 1
  quiet : A.coeff 1 = 0
  eqn : 25*(A*B)+2*(X*derivative A*B)-3*(X*A*derivative B)-25*A = 0

namespace Elim
open Series

def left := slots 0 4
def right := slots 5 11

def clockRow :=
  ((((left.prod right).scalar 25).plus (((var.prod left.deriv).prod right).scalar 2)).diff
    (((var.prod left).prod right.deriv).scalar 3)).diff (left.scalar 25)

def base : List Check.Sum :=
  [Check.minus (left 0) [(1,1)],left 1] ++ (List.range 15).map fun i => clockRow i

variable {K : Type*} [Field K] {σ : ℕ → K} {A B : K[X]}

theorem encode (h : Light A B) : ∃ σ : ℕ → K, Zeroes σ base ∧ Check.eval σ (atom 4) ≠ 0 := by
  let v : ℕ → K := fun i => if i < 5 then A.coeff i else B.coeff (i-5)
  let σ : ℕ → K := fun x => v (decode x)
  have ha : ModelsCoeffs σ left A := by
    apply ModelsCoeffs.slots h.deg.le
    intro i hi
    dsimp [σ]
    rw [value_label v (by omega)]
    simp [v,show i < 5 by omega]
  have hb : ModelsCoeffs σ right B := by
    apply ModelsCoeffs.slots h.low
    intro i hi
    dsimp [σ]
    rw [value_label v (by omega)]
    simp [v]
  have hx := ModelsCoeffs.var σ
  have he : ModelsCoeffs σ clockRow 0 := by
    rw [← h.eqn]
    unfold clockRow
    simpa only [Int.cast_ofNat,map_ofNat] using ((((ha.prod hb).scalar 25).plus
      (((hx.prod ha.deriv).prod hb).scalar 2)).diff
      (((hx.prod ha).prod hb.deriv).scalar 3)).diff (ha.scalar 25)
  refine ⟨σ,Zeroes.append ?_ ?_,?_⟩
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · rw [eval_minus,ha,h.base]
      simp [Check.eval,value_one]
    rw [ha,h.quiet]
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    rw [he,coeff_zero]
  change Check.eval σ (left 4) ≠ 0
  rw [ha,← h.deg,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < A.natDegree by rw [h.deg];decide))

end Elim

end J2.Fourteen345
