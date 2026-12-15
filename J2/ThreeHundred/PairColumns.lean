module

public import J2.ThreeHundred.Table
public import J2.PairColumns.Ten
public import J2.Path.Sieve

/-! # Excluding both marks at the two horizontal points of multiplicity 45 -/

@[expose] public section
noncomputable section
namespace J2.ThreeHundred
open Polynomial Poles Residue Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H : Plane K} {z : K}
variable {T : Plane K} {t : K}

open Opposite

theorem two_sites (h : Horizontal P Q T 2 3 90 10)
    (ht : 10 < (row T).rootMultiplicity t) :
    masses (row T) = [45,45] ∧
      ∃ U V f a, PairColumns.Point P Q U V t f a := by
  obtain ⟨U,w,M,B,u,v,D,c,l,p,g,_,hm⟩ := h.routed ht (lo := 300) (hi := 300)
    (by decide) (by decide)
  have hs : (afterNine 300 300).filter (fun t => decide (t.candidate.g = 100 ∧
      t.candidate.shape.r = 2 ∧ t.candidate.shape.s = 3 ∧ t.height = 10)) =
      [track 2 3 90 10 45 10 5 1 5 4 2 ⟨45,5,[]⟩ [45,45],
       track 2 3 90 10 45 10 5 1 5 4 3 ⟨45,5,[]⟩ [45,45]] := by
    rw [to300]; decide +kernel
  have hl : track 2 3 90 10 M B u v D c l p (masses (row T)) ∈
      [track 2 3 90 10 45 10 5 1 5 4 2 ⟨45,5,[]⟩ [45,45],
       track 2 3 90 10 45 10 5 1 5 4 3 ⟨45,5,[]⟩ [45,45]] := by
    rw [← hs]
    refine List.mem_filter.mpr ⟨?_,decide_eq_true ⟨rfl,rfl,rfl,rfl⟩⟩
    exact List.mem_filter.mpr ⟨g.remaining_mem hm,by simp [Track.nine,nineRow,track]⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,track,Track.mk.injEq,Candidate.mk.injEq,
    Case.mk.injEq,Sieve.Edge.mk.injEq,true_and] at hl
  rcases hl with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,_,hL⟩|⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,_,hL⟩
  · exact ⟨hL,PairColumns.point t g (.inl rfl)⟩
  exact ⟨hL,PairColumns.point t g (.inr rfl)⟩

theorem seventeenth {k : ℕ}
    (g : Routed P Q H z 2 3 90 10 45 10 5 1 5 4 k ⟨45,5,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨w,hw⟩ := h.heavy
  have hh := (two_sites h hw).1
  refine PairColumns.impossible h ?_
  intro t ht
  have hm : (row T).rootMultiplicity t ∈ masses (row T) :=
    (masses_mem _).mpr ⟨t,(GD.root_mem h.ne).mpr ht,rfl⟩
  rw [hh] at hm
  simp at hm
  exact ⟨hm,(two_sites h (by rw [hm]; decide)).2⟩

end J2.ThreeHundred
