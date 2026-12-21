module

public import J2.Degree395
public import J2.FourOhFour.Remaining

/-! # The remaining route through degree 404 has degree pair (297, 396) -/

@[expose] public section
namespace J2
open FourOhFour

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.only_396_of_le_404 (h : MinBad P Q) (hd : Q.totalDegree ≤ 404) :
    P.totalDegree = 297 ∧ Q.totalDegree = 396 ∧ case396 K :=
  h.only_396 h.three_hundred_ninety_six_le (h.le_398_of_le_404 hd)

theorem jc2_404_iff_396 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    JC₂ 404 K ↔ ¬ case396 K := by
  rw [jc2_404_iff]
  exact and_iff_right fun ⟨_,_,_,_,g⟩ => ThreeNinetyOne.track11 g

theorem jc2_404_of_396 (h : JC₂ 396 K) : JC₂ 404 K := by
  apply jc2_of_no_minBad
  intro P Q g hd
  have hq := (g.only_396_of_le_404 hd).2.1.le
  exact g.bad (h P Q (max_le (g.ordered.trans hq) hq) g.keller)

end J2
