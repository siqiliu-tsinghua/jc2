module

public import J2.ThreeNinetyOne.Eleven.ThirteenSyncProject
public import J2.ThreeNinetyOne.Eleven.SepticRise

/-! # Three systems for the two multiplier residues -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic Check.LinearMod
namespace Sync

def extra (mode i : ℕ) :=
  if mode = 1 then 2 else if i = 21 then 1 else if i = 22 then 2 else if i = 23 then 3 else 5

/-- The first two modes use the same finite multipliers, first displaced by
3 and 2, then fixed at these values. Mode 2 handles a pole of the second. -/
def equation (mode i t : ℕ) : ℕ → ℤ :=
  let p := packed values i
  let l := packed values (21+i)
  let r := packed values (42+i)
  let f := p - (3:ℕ) • l - (2:ℕ) • r
  let g := l + leadL i • identity 4
  let h := r + leadR i • identity 4
  if 21 ≤ i then if t = 0 then identity (extra mode i) else 0
  else if mode = 1 then
    if t = 0 then f - leadL i • identity 4 - leadR i • identity 5 else 0
  else if mode = 2 ∧ 10 ≤ i then if t = 0 then h else 0
  else if t = 0 then f else if t = 1 then g else h

def system (mode t : ℕ) : Table := fun i => equation mode i t

def weights (a b : K) (i : ℕ) := if i = 0 then 1 else if i = 1 then a else b

def atRow (x : ℕ → K) : (ℕ → ℤ) →+ K where
  toFun := fun m => ∑ j ∈ Finset.range 16, (m j:K)*x j
  map_zero' := by simp
  map_add' := by
    intro m n
    simp [add_mul,Finset.sum_add_distrib]

variable {x : ℕ → K}

theorem axis_eval (hi : i < 16) : atRow x (identity i) = x i := by
  simp [atRow,identity,hi]

theorem eval_obs (x : ℕ → K) (i : ℕ) : atRow x (packed values i) = response x i := rfl

theorem satisfies {mode r : ℕ}
    (he : ∀ i < r, atRow x (equation mode i 0) + a*atRow x (equation mode i 1) +
      b*atRow x (equation mode i 2) = 0) :
    Rise.Satisfies 16 r (system mode) (weights a b) x := by
  intro i hi
  change ∑ t ∈ Finset.range 3, weights a b t * atRow x (equation mode i t) = 0
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
  simpa only [weights,↓reduceIte,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide,zero_add,one_mul] using he i hi

def regular (x : ℕ → K) (a b : K) (i : ℕ) :=
  response x i-3*response x (21+i)-2*response x (42+i)+
    a*(response x (21+i)+leadL i*x 4)+b*(response x (42+i)+leadR i*x 4)

theorem ordinary (hi : i < 21) (h₁ : m ≠ 1) (h₂ : ¬(m = 2 ∧ 10 ≤ i)) :
    atRow x (equation m i 0) + a*atRow x (equation m i 1) + b*atRow x (equation m i 2) =
    regular x a b i := by
  simp only [equation,regular,hi.not_ge,h₁,h₂,↓reduceIte,
    show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,map_sub,map_add,map_nsmul,
    eval_obs,axis_eval (by decide : 4 < 16)]
  norm_num [nsmul_eq_mul]

theorem additional (hi : 21 ≤ i) (hz : x (extra m i) = 0) :
    atRow x (equation m i 0) + a*atRow x (equation m i 1) + b*atRow x (equation m i 2) = 0 := by
  have hl : extra m i < 16 := by unfold extra; split_ifs <;> decide
  norm_num [equation,hi,axis_eval hl,hz]

end Sync

end Thirteen

end J2.ThreeNinetyOne.Eleven
