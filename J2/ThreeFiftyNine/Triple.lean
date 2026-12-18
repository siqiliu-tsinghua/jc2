module

public import J2.Degree347
public import J2.ThreeFiftyNine.Remaining
public import J2.Eight351.End
public import J2.Seven348.Twin.End

/-! # The sole remaining configuration through degree 359 -/

@[expose] public section
namespace J2

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K}

theorem MinBad.below350 (h : MinBad P Q) (hd : Q.totalDegree ≤ 359) :
    Q.totalDegree ≤ 349 := by
  by_contra! hl
  obtain ⟨_,_,h₁|h₂⟩ := h.remaining359 hl hd
  · exact h₁ (fun g => Eight351.intermediate g)
  exact h₂ (fun g => Eight351.direct g)

theorem MinBad.triple359 (h : MinBad P Q) (hd : Q.totalDegree ≤ 359) :
    P.totalDegree = 232 ∧ Q.totalDegree = 348 ∧
      ∃ U V W : Plane K, ∃ f J r, Seven348.Triple U V W f J r := by
  obtain ⟨hp,hq,U,V,W,f,J,ht|⟨r,ht⟩⟩ := h.remaining349 (h.below350 hd)
  · exact (Seven348.Twin.impossible ht).elim
  exact ⟨hp,hq,U,V,W,f,J,r,ht⟩

end J2
