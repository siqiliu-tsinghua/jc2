module

public import J2.ThreeNinetyOne.Eleven.SepticRoot
public import J2.ThreeNinetyOne.Eleven.SingleRows
public import J2.Check.Frobenius

/-! # Symbolic first rows for a residual seventh power -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent
namespace Test

structure Term where
  terms : Check.Sum

instance : NatCast Term := ⟨fun i => ⟨Check.emit 1 i []⟩⟩
instance : Add Term := ⟨fun x y => ⟨Check.add x.terms y.terms⟩⟩
instance : Sub Term := ⟨fun x y => ⟨Check.minus x.terms y.terms⟩⟩
instance : Mul Term := ⟨fun x y => ⟨Check.mul x.terms y.terms⟩⟩

def holds (σ : ℕ → K) (t : Term) (a : K) : Prop := Check.eval σ t.terms = a

theorem rules (σ : ℕ → K) : Rules (holds σ) := by
  constructor
  · intro i
    change Check.eval σ (Check.emit 1 i []) = _
    simp [Check.eval_emit,Check.eval,Check.value_one]
  · intro x y c d hc hd
    exact (Check.eval_add σ _ _).trans (congrArg₂ (·+·) hc hd)
  · intro x y c d hc hd
    exact (Check.eval_minus σ _ _).trans (congrArg₂ (·-·) hc hd)
  intro x y c d hc hd
  exact (Check.eval_mul σ _ _).trans (congrArg₂ (·*·) hc hd)

theorem holds.eq [CharP K 7] {σ : ℕ → K} {s : Term} {l : Check.Sum}
    (hs : holds σ s a) (he : Check.modZero 7 (Check.minus s.terms l) = true) :
    a = Check.eval σ l := by
  have hd := Check.eval_modZero (σ:=σ) he
  rw [Check.eval_minus,show Check.eval σ s.terms = a from hs,sub_eq_zero] at hd
  exact hd

def args (u v z : K) (i : ℕ) : K := if i = 2 then u else if i = 3 then v else z

def var (i : ℕ) : Term := ⟨[(i,1)]⟩

theorem var_ok (σ : ℕ → K) (hi : Nat.Prime i) : holds σ (var i) (σ i) := by
  simp [holds,var,Check.eval,Check.value_prime σ hi]

def base (tall : Bool) (i : ℕ) : Term :=
  ((DoubleMinus.binom (2*exponent tall) i % 7 : ℕ):Term)

theorem base_ok (σ : ℕ → K) (tall : Bool) :
    Match (holds σ) 49 (base tall) (model K tall) := by
  intro i _
  rw [model,sample,Int.cast_natCast]
  exact (rules σ).num _

def row (tall : Bool) (i : ℕ) : Term :=
  if i < 10 then low2 (base tall) (var 2) (var 3) (var 5) (2+i)
  else low3 (base tall) (var 2) (var 3) (var 5) (3+(i-10))

def weightAt (tall : Bool) (i : ℕ) := if i = 0 then 1 else if i = 7 then lead tall else 0

def expected (tall : Bool) (i : ℕ) : Check.Sum :=
  if i < 10 then Check.times (1,weightAt tall i) [(5,3),(9,3)]
  else Check.times (1,weightAt tall (i-10)) [(15,-4),(27,12)]

set_option maxHeartbeats 1500000 in
theorem low_ok (tall : Bool) :
    (List.range 19).all (fun i =>
      Check.modZero 7 (Check.minus (row tall i).terms (expected tall i))) = true := by
  cases tall <;> decide +kernel

def mean (tall : Bool) :=
  meanSlot (Single.stretch (base tall) (var 2)) ((1:ℕ):Term) (var 3) (var 5)

set_option maxHeartbeats 1600000 in
theorem mean_ok (tall : Bool) :
    Check.modZero 7 (Check.minus (mean tall).terms [(75,2),(135,-8)]) = true := by
  cases tall <;> decide +kernel

end Test

end Septic

end J2.ThreeNinetyOne.Eleven
