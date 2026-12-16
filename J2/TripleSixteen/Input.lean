module

public import J2.TripleSixteen.Spectrum
public import J2.Cover.Masses

/-! # The sixteenfold column at degree 304 -/

@[expose] public section
noncomputable section
namespace J2.TripleSixteen
open Polynomial Residue Poles GD.Triples

open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q H : Plane K} {z : K} {g : ℕ}

theorem multiplicities (h : Branch P Q H z g 3 4 60 16 4 1 4 3 3) :
    SimpleOrTriple (GD.unitLeading (col H)) := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hc := h.corners ho hz
  rw [show (Sieve.Edge.mk 60 16 4 1 4 3 3).corners 3 4 =
    [(0,[3,3,3,1,1,1,1,1,1]),(0,[3,3,3,3,1,1,1]),(0,[3,3,3,3,3])]
    by decide +kernel] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  obtain ⟨xs,_,_,hh,hl⟩ := Cover.large (h.column_positions ho) 1
  intro a ha
  by_cases he : a = 0
  · subst a
    have := (Cover.positive_zero h).2
    omega
  apply hl a he
  intro ht
  obtain ⟨hu,hv⟩ := hh a ht
  rcases hc with ⟨_,hc⟩|⟨_,hc⟩|⟨_,hc⟩ <;> rw [hc] at hu <;> simp at hu <;> omega

theorem input (h : Branch P Q H z 76 3 4 60 16 4 1 4 3 3) :
    ∃ (n : ℕ) (A H L T : K[X]) (c J : K), (n = 4 ∨ n = 5) ∧ Model n A H L T c J := by
  obtain ⟨U,V,R,J,d,_,_⟩ := Cover.full h (γ := 5) rfl rfl
  obtain ⟨x,_,hx,_⟩ := Cover.orbit h
  have hs := multiplicities h
  obtain ⟨w,hm,hv⟩ := zero_moments d.toFace hs (fun _ => tests d hs)
  obtain ⟨ha,hb⟩ := Cover.positive_zero h
  obtain ⟨n,A,B,L,T,c,hc⟩ := collect d.toFace hs hm hv
    ⟨x,(mem_group (by decide)).mpr (hx x rfl)⟩ (by omega)
  exact ⟨n,A,B,L,T,c,J,hc⟩

end J2.TripleSixteen
