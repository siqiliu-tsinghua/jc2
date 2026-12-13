module

public import J2.Rising

/-! # Degree consequences of the rising-edge constraint -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q : Plane K}

theorem MinBad.centered (h : MinBad P Q) :
    ∃ P' Q' : Plane K, ∃ r s A B M, Centered P' Q' r s A B M ∧
      P'.totalDegree = P.totalDegree ∧ Q'.totalDegree = Q.totalDegree := by
  obtain ⟨F,G,r,s,A,B,hn,hf,hg⟩ := h.normal
  obtain ⟨c,M,hc⟩ := hn.center
  refine ⟨_,_,r,s,A,B,M,hc,?_,?_⟩
  · rw [hc.data.left,← hn.data.left,hf]
  · rw [hc.data.right,← hn.data.right,hg]

theorem MinBad.gcd_nine_le (h : MinBad P Q) :
    9 ≤ P.totalDegree.gcd Q.totalDegree := by
  obtain ⟨F,G,r,s,A,B,M,hc,hf,hg⟩ := h.centered
  rw [← hf,← hg,← hc.data.gcd_eq]
  exact hc.nine

theorem MinBad.twenty_seven_le (h : MinBad P Q) : 27 ≤ Q.totalDegree := by
  obtain ⟨g,r,s,hd⟩ := h.data
  have hg := h.gcd_nine_le
  rw [← hd.gcd_eq] at hg
  rw [hd.right]
  exact Nat.mul_le_mul hd.three_le hg

theorem jc2_le_26 (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    JC₂ 26 K :=
  jc2_of_no_minBad fun _ _ h hd => (show ¬ 27 ≤ 26 by decide) (h.twenty_seven_le.trans hd)

end J2
