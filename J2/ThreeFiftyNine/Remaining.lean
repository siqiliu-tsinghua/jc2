module

public import J2.Path.Survivor
public import J2.ThreeFiftyNine.Table
public import J2.WideTriple.SevenEnd
public import J2.Six350.End
public import J2.Nine350.End
public import J2.Five357.End
public import J2.Six352.End
public import J2.TwentyEight352.End

/-! # Only the two tracks of degree 351 survive between degrees 350 and 359 -/

@[expose] public section
namespace J2
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K}

theorem MinBad.remaining359 (h : MinBad P Q) (hl : 350 ≤ Q.totalDegree)
    (hd : Q.totalDegree ≤ 359) :
    P.totalDegree = 234 ∧ Q.totalDegree = 351 ∧
      (¬ (track 2 3 90 27 33 12 3 1 3 2 8 ⟨90,9,[(⟨90,27,19,5,9⟩,[3])]⟩ [90]).excluded K ∨
       ¬ (track 2 3 87 30 87 30 3 1 3 2 8 ⟨87,3,[]⟩ [87]).excluded K) := by
  obtain ⟨t,ht,hn,hp,hq⟩ := h.survivor hl hd
  rw [to359] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hn (fun g => WideTriple.Seven.exclude g.toBranch)).elim
  · exact (hn (fun g => Five357.exclude g)).elim
  · exact (hn (fun g => Six352.exclude g)).elim
  · exact ⟨hp,hq,.inl hn⟩
  · exact (hn (fun g => Six350.two g.toBranch)).elim
  · exact (hn (fun g => Six350.three g.toBranch)).elim
  · exact (hn (fun g => Six350.five g.toBranch)).elim
  · exact (hn (fun g => Nine350.exclude g.toBranch)).elim
  · exact (hn (fun g => TwentyEight352.exclude g)).elim
  · exact ⟨hp,hq,.inr hn⟩

end J2
