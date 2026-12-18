module

public import J2.Seven348.Triple.Anchor
public import J2.Seven348.Common.Cap

/-! # Assembling the capped rows, the primitive and the three local frames -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

open Good IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f M G U B : K[X]} {J r c : K}

structure Source (r J : K) (M G U B : K[X]) (c : K) : Prop where
  count : ({r,1,0} : Finset K).card = 3
  clock : ClockData (Cleared.base r) M G c
  pos : c ≠ 0
  first : U.natDegree ≤ 15
  fifth : B.natDegree ≤ 3
  degree : (GD.twoFactor 2 9 1 (Cleared.base r) M U).natDegree ≤ 8
  localAt : ∀ z ∈ ({r,1,0} : Finset K), ∃ d σ,
    Local (Cleared.base r) M (GD.twoFactor 2 9 1 (Cleared.base r) M U) B J z d σ

theorem source (h : Triple P Q R f J r) :
    ∃ M G U B c, f = Cleared.base r^7*M ∧ Source r J M G U B c := by
  obtain ⟨P,Q,R,h,hp,hq⟩ := Common.triple_cap h
  obtain ⟨M,t⟩ := Cleared.triple h
  obtain ⟨B,D,E,v⟩ := t.expansion hp hq
  obtain ⟨hc,hs⟩ := Cleared.roots h
  have hd := h.degree
  rw [t.factor,natDegree_mul ((nodes_monic _).pow _).ne_zero t.top.ne_zero,
    natDegree_pow,nodes_degree,hc] at hd
  have he := v.det
  rw [hc] at he
  have row : Cleared.Rows f r J M B D E := by
    refine ⟨t.top,by omega,by rw [← hs,t.factor],?_,?_,?_,by omega,?_⟩
    · exact v.first.trans (by rw [hc])
    · exact v.second.trans (by rw [hc])
    · exact v.third.trans (by rw [hc])
    intro z hz
    rw [← hs] at hz ⊢
    exact v.read _ (by by_contra hn; exact nodes_eval hn hz)
  obtain ⟨G,hG,he⟩ := Cleared.reduced h row
  rw [← hs] at he
  obtain ⟨U,hu,hd,hD⟩ := primitive t hc he
  obtain ⟨H,c,hn,b⟩ := clock_data (nodes_monic _) t.top
    ((nodes_degree _).trans hc) row.degree hG he
  refine ⟨M,H,U,B,c,row.factor,hc,?_,hn,hu,row.first,?_,?_⟩
  · rw [← hs]; exact b
  · rw [← hs]; exact hd
  intro z hz
  obtain ⟨Z,cle,hB,_,_⟩ := v.quotient
  obtain ⟨g,y,w⟩ := window hc hz
  obtain ⟨d,σ,hd,hf,he,hi,h₁,h₅,hv⟩ := (position t cle hz w hD hB).read
  rw [← hs]
  exact ⟨d,σ,hd,hf,he,hi,h₁,h₅,g,y,w,hv⟩

end J2.Seven348.Triple
