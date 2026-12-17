module

public import J2.Check.Series
public import J2.Check.Rewrite

/-! # The degree-four factor and the two prescribed endpoint values -/

@[expose] public section
noncomputable section
namespace J2.Seven345
open Polynomial Check

structure Light {K : Type*} [Field K] (A B : K[X]) (u : K) : Prop where
  deg : A.natDegree ≤ 4
  low : B.natDegree ≤ 6
  unit : u^5 = 1
  base : A.coeff 0 = 1
  atOne : A.eval 1 = u^3
  slope : (derivative A).eval 1 = u^3*(u*(A.coeff 1-1)-1)
  eqn : let F : K[X] := X*(X-1)
        11*(derivative F*A*B)-F*derivative A*B-3*(F*A*derivative B)-1 = 0

namespace Elim
open Series

def left := slots 0 4
def right := slots 5 6
def phase := atom 12
def rule := minus (powSum phase 5) [(1,1)]
def arch := var.prod (var.diff (Series.const 1))

def clockRow :=
  ((((arch.deriv.prod left).prod right).scalar 11).diff
    ((arch.prod left.deriv).prod right) |>.diff
    (((arch.prod left).prod right.deriv).scalar 3)).diff (Series.const 1)

def endpoint := minus (left.sample 4 1) (powSum phase 3)
def slope := minus (left.deriv.sample 4 1)
  (mul (powSum phase 3) (minus (mul phase (minus (left 1) [(1,1)])) [(1,1)]))

def base : List Check.Sum :=
  [minus (left 0) [(1,1)],minus (scaleSum 4 endpoint) slope,endpoint] ++
    (List.range 11).map clockRow

variable {K : Type*} [Field K] {A B : K[X]} {u : K}

theorem encode (h : Light A B u) :
    ∃ σ : ℕ → K, Zeroes σ base ∧ Check.eval σ rule = 0 := by
  let v : ℕ → K := fun i => if i < 5 then A.coeff i else if i < 12 then B.coeff (i-5) else u
  let σ : ℕ → K := fun x => v (decode x)
  have ha : ModelsCoeffs σ left A := by
    apply ModelsCoeffs.slots h.deg
    intro i hi
    dsimp [σ]
    rw [value_label v (by omega)]
    simp [v,show i < 5 by omega]
  have hb : ModelsCoeffs σ right B := by
    apply ModelsCoeffs.slots h.low
    intro i hi
    dsimp [σ]
    rw [value_label v (by omega)]
    simp [v,show 5+i < 12 by omega]
  have hu : Check.eval σ phase = u := by
    rw [phase,eval_atom v (by decide)]
    rfl
  have hx := ModelsCoeffs.var σ
  have hc : ModelsCoeffs σ (Series.const 1) 1 := by simpa using ModelsCoeffs.const σ 1
  have hf : ModelsCoeffs σ arch (X*(X-1)) := hx.prod (hx.diff hc)
  have he : ModelsCoeffs σ clockRow 0 := by
    rw [← h.eqn]
    unfold clockRow
    simpa only [Int.cast_ofNat,map_ofNat] using ((((hf.deriv.prod ha).prod hb).scalar 11).diff
      ((hf.prod ha.deriv).prod hb) |>.diff (((hf.prod ha).prod hb.deriv).scalar 3)).diff hc
  have h₀ : Check.eval σ endpoint = 0 := by
    rw [endpoint,eval_minus,ha.sample 1 h.deg,eval_powSum,hu,Nat.cast_one,h.atOne,sub_self]
  have h₁ : Check.eval σ slope = 0 := by
    have hd : (derivative A).natDegree ≤ 4 := (natDegree_derivative_le A).trans (by have := h.deg; omega)
    rw [slope,eval_minus,ha.deriv.sample 1 hd,Check.eval_mul,eval_powSum,hu,eval_minus,
      Check.eval_mul,hu,eval_minus,ha,Nat.cast_one,h.slope]
    simp [Check.eval,value_one]
  refine ⟨σ,Zeroes.append ?_ ?_,?_⟩
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · rw [eval_minus,ha,h.base]
      simp [Check.eval,value_one]
    · rw [eval_minus,eval_scaleSum,h₀,h₁,mul_zero,sub_zero]
    exact h₀
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    rw [he,coeff_zero]
  rw [rule,eval_minus,eval_powSum,hu,h.unit]
  simp [Check.eval,value_one]

end Elim
end J2.Seven345
