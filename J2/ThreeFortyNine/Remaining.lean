module

public import J2.Degree344
public import J2.Path.Survivor
public import J2.ThreeFortyNine.Table
import J2.Fourteen345.End
import J2.Seven345.End
import J2.ThreeFortyNine.Eleven
import J2.ThreeFortyNine.Fifteen
public import J2.Twenty345.Reverse.Fifth
public import J2.Seven348.Input

/-! # Two possible degree pairs for a minimal counterexample through degree 349 -/

@[expose] public section
namespace J2
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K}

namespace ThreeFortyNine

def Twenty (K : Type*) [Field K] : Prop :=
  ∃ U V W : Plane K, ∃ f J l, Twenty345.Reverse.Window U V W f J l ∧
    ∃ s m u A B v, Twenty345.Link f s m u (3*J^2/49) A B v ∧ B.natDegree = 1

def Sevens (K : Type*) [Field K] : Prop :=
  ∃ U V W : Plane K, ∃ f J, Seven348.Twin U V W f J ∨ ∃ r, Seven348.Triple U V W f J r

private theorem twenty {k : ℕ} {H : Plane K} {z : K}
    (g : Branch P Q H z 115 2 3 95 20 5 1 5 4 k) (hk : k = 2 ∨ k = 3) :
    Twenty K := by
  obtain ⟨_,_,_,_,h⟩ := Twenty345.input g hk
  obtain ⟨_,_,_,l,w⟩ := Twenty345.Reverse.windows h
  choose T ht using MomentOrder.moment_table w.table (by decide) (by decide)
  obtain ⟨s,m,u,A,B,v,a,_⟩ := w.toInput.link ht
  exact ⟨_,_,_,_,_,l,w,s,m,u,A,B,v,a,a.degreeU⟩

end ThreeFortyNine

open ThreeFortyNine

theorem MinBad.remaining349 (h : MinBad P Q) (hd : Q.totalDegree ≤ 349) :
    P.totalDegree = 230 ∧ Q.totalDegree = 345 ∧ Twenty K ∨
    P.totalDegree = 232 ∧ Q.totalDegree = 348 ∧ Sevens K := by
  obtain ⟨t,ht,hn,hp,hq⟩ := h.survivor h.three_hundred_forty_five_le hd
  rw [to349] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (hn (fun g => Seven345.exclude g)).elim
  · exact (hn (fun g => Fourteen345.exclude g)).elim
  · exact (hn (fun g => eleven g)).elim
  · exact (hn (fun g => fifteen g)).elim
  · refine .inr ⟨hp,hq,?_⟩
    by_contra he
    exact hn (fun g => he (Seven348.input g.toBranch))
  · refine .inl ⟨hp,hq,?_⟩
    by_contra he
    exact hn (fun g => he (twenty (k := 2) g.toBranch (.inl rfl)))
  · refine .inl ⟨hp,hq,?_⟩
    by_contra he
    exact hn (fun g => he (twenty (k := 3) g.toBranch (.inr rfl)))

end J2
