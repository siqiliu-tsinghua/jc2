module

public import J2.Eight351.Link
public import J2.Poles.Nodes

/-! # The octuple multiplicities on the direct column -/

@[expose] public section
noncomputable section
namespace J2.Eight351
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R Z : Plane K} {f M : K[X]} {J z r : K}

theorem cases (h : Branch P Q H z 117 2 3 87 30 3 1 3 2 8) :
    ∃ U V W : Plane K, ∃ f j, Poles.Data 2 3 3 2 30 4 U V W f j ∧
      f.rootMultiplicity 0 = 1 ∧ (∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8) ∧
      ((group f 8).card = 2 ∨ (group f 8).card = 3) := by
  obtain ⟨U,V,W,j,d,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 87 30 3 1 3 2 8).corners 2 3 =
      [(0,[8,8,1,1,1,1,1,1,1,1,1,1,1,1,1]),(0,[8,8,8,1,1,1,1,1])] by decide +kernel,
    List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at hc
  obtain ⟨hp,hl⟩ := Cover.positive_zero h
  have h₀ := h.column_positions ho
  let F := GD.unitLeading (col H)
  have hn : F.rootMultiplicity 0 = 1 := by unfold F; omega
  have hd (t : K) (ht : t ≠ 0) : F.rootMultiplicity t = L.rootMultiplicity t := by
    simpa using h₀.order ht
  refine ⟨U,V,W,F,j,d,hn,?_,?_⟩
  · intro t
    by_cases ht : t = 0
    · rw [ht,hn]; exact .inl le_rfl
    rw [hd _ ht]
    by_cases h' : L.rootMultiplicity t ≤ 1
    · exact .inl h'
    have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem h₀.ne).mpr (by omega),rfl⟩
    rcases hc with hc|hc <;> simp [hc.2] at hm <;> omega
  have he : group F 8 = group L 8 := by
    ext t
    rw [mem_group (by decide : 0 < 8),mem_group (by decide : 0 < 8)]
    by_cases ht : t = 0
    · rw [ht,hn,rootMultiplicity_eq_zero (show ¬ L.IsRoot 0 from h₀.nz)]
      decide
    rw [hd _ ht]
  rw [he,group,← show ((Opposite.masses L).map fun n => if n = 8 then 1 else 0).sum =
      (L.roots.toFinset.filter fun t => L.rootMultiplicity t = 8).card by
        rw [Opposite.masses_sum,Finset.card_filter]]
  rcases hc with hc|hc <;> rw [hc.2] <;> decide

end J2.Eight351
