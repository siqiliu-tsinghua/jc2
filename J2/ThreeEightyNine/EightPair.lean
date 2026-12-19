module

public import J2.Eight351.Pair
public import J2.ThreeEightyNine.Table
public import J2.Poles.Nodes

/-! # Multiplicity patterns and the two-site case in degree 387 -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R Z : Plane K} {f M : K[X]} {J z r : K}

theorem cases (h : Branch P Q H z 129 2 3 96 33 3 1 3 2 8) :
    ∃ U V W : Plane K, ∃ f j, Poles.Data 2 3 3 2 33 4 U V W f j ∧
      f.rootMultiplicity 0 = 1 ∧ (∀ z : K, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8) ∧
      ((group f 8).card = 2 ∨ (group f 8).card = 3 ∨ (group f 8).card = 4) := by
  obtain ⟨U,V,W,j,d,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 96 33 3 1 3 2 8).corners 2 3 =
      [(0,[8,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]),(0,[8,8,8,1,1,1,1,1,1,1,1]),(0,[8,8,8,8])] by decide +kernel,
    List.mem_cons,List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at hc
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
    rcases hc with hc|hc|hc <;> simp [hc.2] at hm <;> omega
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
  rcases hc with hc|hc|hc <;> rw [hc.2] <;> decide

open Octuple Minors

theorem pair (h : Poles.Data 2 3 3 2 33 4 P Q R f J)
    (hs : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (hc : (group f 8).card = 2) : False := by
  obtain ⟨z,w,hne,he⟩ := Finset.card_eq_two.mp hc
  have h₈ (a : K) : f.rootMultiplicity a = 8 ↔ a = z ∨ a = w := by
    rw [← mem_group (by decide : 0 < 8),he,Finset.mem_insert,Finset.mem_singleton]
  have hz := (h₈ z).mpr (.inl rfl)
  have hw := (h₈ w).mpr (.inr rfl)
  have u := h.toFace
  have hp : Octuple.Pair P Q 66 z w := by
    refine ⟨by decide,hne,?_,?_,?_,u.source⟩
    · rw [h.first,order_pow h.monic.ne_zero,hz]
    · rw [h.first,order_pow h.monic.ne_zero,hw]
    intro t h₁ h₂
    rw [h.first,order_pow h.monic.ne_zero]
    have := (hs t).resolve_right (fun ht => ((h₈ t).mp ht).elim h₁ h₂)
    omega
  obtain ⟨μ,h₁⟩ := local_block u hz hne
  obtain ⟨ν,h₂⟩ := local_block u hw hne.symm
  have ht : Residue.Table P Q R 66 99 4 := h.table
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have hd := (hp.full h₁ h₂ (forward_table hT) rfl).2
  have hr : Source (invert 4 66 P) (invert 4 99 Q) 258 387 2 :=
    ht.source hp.source (by decide) (by decide) (by decide)
  exact hd (ceiling ht hT (by decide) (k := 136) (by decide)
    (MomentOrder.ratio_of_source hr) (by decide)
    (I := (Fin.val : Fin 8 → ℕ)) (J := Fin.val) (d := 7)
    (fun r => by omega) (fun s => by omega)
    (i := 32) (j := 1280) (by simp [Fin.sum_univ_succ]) (by decide))

end J2.ThreeEightyNine.Eights
