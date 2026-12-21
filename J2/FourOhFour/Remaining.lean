module

public import J2.Degree389
public import J2.ThreeNinetyOne.Remaining
public import J2.ThreeNinetyFive.Last
public import J2.ThreeNinetyEight.Remaining
public import J2.FourOhFour.From398

/-! # The two remaining routes for the Jacobian conjecture through degree 404 -/

@[expose] public section
namespace J2

def FourOhFour.case390 (K : Type*) [Field K] : Prop :=
  ∃ (P Q H : Plane K) (z : K), Routed P Q H z 4 5 66 12 66 12 6 1 6 5 11 ⟨66,6,[]⟩

def FourOhFour.case396 (K : Type*) [Field K] : Prop :=
  ∃ (P Q H : Plane K) (z : K), Routed P Q H z 3 4 72 27 72 27 3 1 9 2 24 ⟨72,9,[]⟩

open FourOhFour

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.remaining_404 (h : MinBad P Q) (hd : Q.totalDegree ≤ 404) :
    (P.totalDegree = 312 ∧ Q.totalDegree = 390 ∧ case390 K) ∨
    (P.totalDegree = 297 ∧ Q.totalDegree = 396 ∧ case396 K) := by
  rcases le_or_gt 396 Q.totalDegree with hl|hl
  · exact .inr (h.only_396 hl (h.le_398_of_le_404 hd))
  exact .inl (h.only_390 h.three_hundred_ninety_le (h.le_three_hundred_ninety_one (by omega)))

theorem jc2_404_iff (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    JC₂ 404 K ↔ ¬ case390 K ∧ ¬ case396 K := by
  constructor
  · intro h
    constructor
    · rintro ⟨P,Q,H,z,g⟩
      have hq : Q.totalDegree = 390 := g.degrees.right
      exact g.minimal.bad (h P Q (max_le (g.minimal.ordered.trans (by omega))
        (by omega)) g.minimal.keller)
    rintro ⟨P,Q,H,z,g⟩
    have hq : Q.totalDegree = 396 := g.degrees.right
    exact g.minimal.bad (h P Q (max_le (g.minimal.ordered.trans (by omega))
      (by omega)) g.minimal.keller)
  rintro ⟨ha,hb⟩
  apply jc2_of_no_minBad
  intro P Q g hd
  rcases g.remaining_404 hd with ⟨_,_,ha'⟩|⟨_,_,hb'⟩
  · exact ha ha'
  exact hb hb'

end J2
