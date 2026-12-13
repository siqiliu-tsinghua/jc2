module

public import J2.Cover.Masses
public import J2.GD.Triples.End

/-! # The two and three triple-point configurations of the 44/12 column -/

@[expose] public section
noncomputable section
namespace J2.TwoTwentyFour
open Polynomial Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H U V B R : Plane K} {z J : K} {g : ℕ}

theorem eighth_local (h : Branch P Q H z g 3 4 44 12 4 1 4 3 3)
    (hf : Poles.Face 3 4 4 3 12 U V (GD.unitLeading (col H)) J)
    (hp : Piece U V B R (3*12) 40) (hb : border B = border U) : entry R 5 35 ≠ 0 := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 44 12 4 1 4 3 3).corners 3 4 =
    [(0,[3,3,1,1,1,1,1]),(0,[3,3,3,1,1])] by decide +kernel] at hc
  have hm : Opposite.masses L = [3,3,1,1,1,1,1] ∨ Opposite.masses L = [3,3,3,1,1] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
    exact hc.imp And.right And.right
  obtain ⟨xs,hn,hd,hh,hl⟩ := Cover.large (h.column_positions ho) 1
  obtain ⟨h₀,h₁⟩ := Cover.positive_zero h
  apply GD.Triples.noncancel hf hp hb ((rootMultiplicity_pos hf.monic.ne_zero).mp h₀) hn
  · intro a ha
    obtain ⟨he,ht⟩ := hh a ha
    rcases hm with hm|hm <;> rw [hm] at he <;> simp at he <;> omega
  · intro a ha
    by_cases he : a = 0
    · subst a; omega
    exact hl a he ha
  · rw [hd]
    rcases hm with hm|hm <;> rw [hm] <;> decide

theorem eighth (h : Branch P Q H z 56 3 4 44 12 4 1 4 3 3) : False := by
  obtain ⟨U,V,R,j,h',_,_⟩ := Cover.full h (γ := 5) rfl rfl
  exact eighth_local h h'.toFace (h'.table.forward 40) rfl
    (h'.vanish (E := 168) (F := 224) (i := 5) (u := 60)
      (by decide) rfl rfl (by decide) rfl (by decide))

end J2.TwoTwentyFour
