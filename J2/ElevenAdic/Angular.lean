module

public import J2.ElevenAdic.Slots
public import J2.Check.Jet
public import J2.Check.Facts

/-! # Sparse equations for both sides of a monomial reduction -/

@[expose] public section
noncomputable section
namespace J2.ElevenAdic
open Polynomial GD Good ElevenFive IsLocalRing

variable {K : Type*} [Field K] {j k i m n : ℕ} {f g : K[X]} {J a : K}
variable {O : ValuationSubring K}
local notation "E" => ResidueField O
local notation "red" => residue O

open Check

def fkey (j i : ℕ) := if i < 12 then (if i = j then 1 else label i) else 0
def gkey (k i : ℕ) := if i < 19 then (if i = k then 1 else label (12+i)) else 0

def keyed (m : ℕ) (a : ℤ) : Check.Sum :=
  if m = 0 ∨ a = 0 then [] else [(m,a)]

theorem eval_keyed (σ : ℕ → K) (m : ℕ) (a : ℤ) :
    Check.eval σ (keyed m a) = a*value σ m := by
  unfold keyed
  split
  · rename_i he
    rcases he with rfl | rfl <;> simp [Check.eval,value]
  simp [Check.eval]

def angular (j k d : ℕ) : Check.Sum :=
  Check.add (foldSums ((List.range (d+1)).map fun i =>
    if wt j j i + wt j k (d-i) = wt j (j+k) d then
      keyed (fkey j i*gkey k (d-i)) (5*(i:ℤ)-3*(d-i:ℕ)) else []))
    (if wt j (j+k) d = height j k then [(label 34,-1)] else [])

def direction (j : ℕ) : Check.Sum :=
  foldSums ((List.range 12).map fun i =>
    if wt j j i = west j then keyed (fkey j i) ((i:ℤ)-j) else [])

def angles (j k : ℕ) : List Check.Sum :=
  direction j :: (List.range 29).map fun i => angular j k (i+1)

namespace Zoom

variable (h : Zoom O j k)

theorem fkey_value (i : ℕ) : value h.env (fkey j i) = h.U i := by
  by_cases hi : i < 12
  · rw [fkey,ite_eq_left hi]
    by_cases hij : i = j
    · rw [hij,ite_eq_left rfl,value_one,h.U_base]
    rw [ite_eq_right hij,h.slotU hi]
  rw [fkey,ite_eq_right hi,h.U_off (by omega)]
  simp [value]

theorem gkey_value (i : ℕ) : value h.env (gkey k i) = h.V i := by
  by_cases hi : i < 19
  · rw [gkey,ite_eq_left hi]
    by_cases hij : i = k
    · rw [hij,ite_eq_left rfl,value_one,h.V_base]
    rw [ite_eq_right hij,h.slotV hi]
  rw [gkey,ite_eq_right hi,h.V_off (by omega)]
  simp [value]

theorem angles_zero : Zeroes h.env (angles j k) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · rw [direction,eval_range,← h.moment]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp [eval_keyed,h.fkey_value,Check.eval]
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  have ht := List.mem_range.mp hi
  have he := h.edges (d := i+1) (by omega) (by omega)
  rw [angular,Check.eval_add,eval_range]
  suffices heq : ∑ r ∈ Finset.range (i+1+1), Check.eval h.env
      (if wt j j r + wt j k (i+1-r) = wt j (j+k) (i+1) then
        keyed (fkey j r*gkey k (i+1-r)) (5*(r:ℤ)-3*(i+1-r:ℕ)) else []) =
        lead j k (i+1) h.U h.V by
    rw [heq,he]
    split <;> simp [Check.eval,h.slotJ]
  unfold lead
  refine Finset.sum_congr rfl fun r _ => ?_
  split <;> simp [Check.eval,eval_keyed,value_mul,h.fkey_value,h.gkey_value,mul_assoc]

end Zoom

end J2.ElevenAdic
