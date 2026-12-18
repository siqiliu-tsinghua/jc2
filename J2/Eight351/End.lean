module

public import J2.Eight351.Pair
public import J2.Eight351.Initial
public import J2.Eight351.Box

/-! # The two octuple paths at degree 351 -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R Z : Plane K} {f M : K[X]} {J z r : K}


theorem triple (h : Poles.Data 2 3 3 2 30 4 P Q R f J)
    (hz : f.rootMultiplicity 0 = 1)
    (hs : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (hc : (group f 8).card = 3) : False := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hc
  have h₈ (x : K) : f.rootMultiplicity x = 8 ↔ x ∈ [a,b,c] := by
    rw [← mem_group (by decide : 0 < 8),he]
    simp
  have hn : (0:K) ∉ [a,b,c] := by rw [← h₈,hz]; decide
  have ht : Octuple.Trio f a b c := by
    refine ⟨(rootMultiplicity_pos h.monic.ne_zero).mp (by omega),?_,fun x => (h₈ x).mpr,?_⟩
    · rw [List.nodup_cons]
      exact ⟨hn,by simp [hab,hac,hbc]⟩
    exact fun x hx => (hs x).resolve_right (mt (h₈ x).mp hx)
  obtain ⟨U,V,W,g,hu,hv⟩ := bounds h ht
  exact exclude_box g.toFace ht hu hv

theorem direct (g : Routed P Q H z 2 3 87 30 87 30 3 1 3 2 8 ⟨87,3,[]⟩) : False := by
  obtain ⟨U,V,W,f,j,h,hn,hs,hc⟩ := cases g.toBranch
  rcases hc with hc|hc
  · exact pair h hs hc
  exact triple h hn hs hc

end J2.Eight351
