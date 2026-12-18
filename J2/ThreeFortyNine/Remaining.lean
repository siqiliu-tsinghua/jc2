module

public import J2.Degree344
public import J2.Path.Survivor
public import J2.ThreeFortyNine.Table
public import J2.Fourteen345.End
public import J2.Seven345.End
public import J2.ThreeFortyNine.Eleven
public import J2.ThreeFortyNine.Fifteen
public import J2.Twenty345.End
public import J2.Seven348.Input

/-! # The only possible degree pair for a minimal counterexample through degree 349 -/

@[expose] public section
namespace J2
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K}

namespace ThreeFortyNine

def Sevens (K : Type*) [Field K] : Prop :=
  ∃ U V W : Plane K, ∃ f J, Seven348.Twin U V W f J ∨ ∃ r, Seven348.Triple U V W f J r

end ThreeFortyNine

open ThreeFortyNine

theorem MinBad.remaining349 (h : MinBad P Q) (hd : Q.totalDegree ≤ 349) :
    P.totalDegree = 232 ∧ Q.totalDegree = 348 ∧ Sevens K := by
  obtain ⟨t,ht,hn,hp,hq⟩ := h.survivor h.three_hundred_forty_five_le hd
  rw [to349] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hn (fun g => Seven345.exclude g)).elim
  · exact (hn (fun g => Fourteen345.exclude g)).elim
  · exact (hn (fun g => eleven g)).elim
  · exact (hn (fun g => fifteen g)).elim
  · refine ⟨hp,hq,?_⟩
    by_contra he
    exact hn (fun g => he (Seven348.input g.toBranch))
  · exact (hn (fun g => Twenty345.exclude g.toBranch (.inl rfl))).elim
  · exact (hn (fun g => Twenty345.exclude g.toBranch (.inr rfl))).elim

end J2
