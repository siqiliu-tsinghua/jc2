module

public import J2.TripleClock.Data38
public import J2.TripleClock.Data53
public import J2.TripleClock.Data60
public import J2.Good.Closed

/-! # Exclusion of the three labelled eightfold positions -/

@[expose] public section
noncomputable section
namespace J2.TripleClock
open Polynomial Eightfold Eightfold.Mother

variable {K : Type*} [Field K] {F L R V H S T : K[X]} {a b c d e z w u k l j : K}
    {i n m : ℕ}
variable [IsAlgClosed K]

theorem Model.modular [CharP K 61] (h : Model z w k l L R V)
    (hn : NontrivialModel z w L R V) : False := by
  obtain ⟨t,e,A,Q,he,hs⟩ := h.chart hn
  rcases he with rfl|rfl|rfl
  · exact Certificate.sound check38 (t := t) (A := A) (R := Q) (by simpa using hs)
  · exact Certificate.sound check53 (t := t) (A := A) (R := Q) (by simpa using hs)
  exact Certificate.sound check60 (t := t) (A := A) (R := Q) (by simpa using hs)

/-- Exclusion over any algebraically closed field of characteristic zero.
The auxiliary degree-22 identity guarantees a nonzero clock after reduction. -/
theorem Model.impossible [CharZero K] (h : Model z w k l L R V) (hz : z ≠ 0) : False := by
  obtain ⟨O,hO⟩ := Good.over_prime K (by decide : Nat.Prime 61)
  let _ := Good.closed_residue O
  obtain ⟨_,_,_,_,_,_,_,hs,hn⟩ := h.specialize hz O
  exact hs.modular hn

end J2.TripleClock
