module

public import J2.Pair400.Site
public import J2.FourHundred.Table
public import J2.Path.OtherCenters

/-! # 水平第十六条迫使另一端也有九重角 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open Opposite Sieve
variable [CharZero K] [IsAlgClosed K]

theorem track_at (h : Horizontal P Q T 3 4 90 10) (ht : 10 < (row T).rootMultiplicity t) :
    masses (row T) = [45,45] ∧ ∃ H w, Route16 (translateX t P) (translateX t Q) H w := by
  obtain ⟨U,w,M,B,u,v,D,c,l,p,g,_,hm⟩ := h.routed ht (lo := 400) (hi := 400)
    (by decide) (by decide)
  have hs : (afterNine 400 400).filter (fun t => decide (t.candidate.g = 100 ∧
      t.candidate.shape.r = 3 ∧ t.candidate.shape.s = 4 ∧ t.height = 10)) =
      [track 3 4 90 10 45 10 5 1 5 4 9 ⟨45,5,[]⟩ [45,45]] := by
    rw [to400]; decide +kernel
  have hl : track 3 4 90 10 M B u v D c l p (masses (row T)) ∈
      [track 3 4 90 10 45 10 5 1 5 4 9 ⟨45,5,[]⟩ [45,45]] := by
    rw [← hs]
    refine List.mem_filter.mpr ⟨?_,decide_eq_true ⟨rfl,rfl,rfl,rfl⟩⟩
    exact List.mem_filter.mpr ⟨g.remaining_mem hm,by simp [Track.nine,nineRow,track]⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,track,Track.mk.injEq,Candidate.mk.injEq,
    Case.mk.injEq,Sieve.Edge.mk.injEq,true_and] at hl
  rcases hl with ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,hL⟩
  exact ⟨hL,U,w,g⟩

theorem twin (h : Route16 P Q H z) :
    ∃ (d w : K) (U V R S : Plane K), d ≠ 0 ∧ Site P Q U V (z^5) ∧
      Site (translateX d P) (translateX d Q) R S w := by
  obtain ⟨T,g⟩ := h.centered.toNormal.horizontal_data
  have he : (row T).rootMultiplicity 0 = 45 := g.order_zero h.centered
  have hm := (track_at g (t := 0) (by rw [he]; decide)).1
  have hx : Gaps 1 (row T) := fun _ _ _ _ h => h
  obtain ⟨d,hd,hp,_⟩ := hx.order_at_zero g.ne (by rw [he,g.degree]; decide)
  have mh := (masses_mem _).mpr ⟨d,(GD.root_mem g.ne).mpr hp,rfl⟩
  rw [hm] at mh
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at mh
  obtain ⟨_,H',w,h'⟩ := track_at g (t := d) (by rw [mh]; decide)
  obtain ⟨U,V,hU⟩ := site h
  obtain ⟨R,S,hR⟩ := site h'
  exact ⟨d,w^5,U,V,R,S,hd,hU,hR⟩

end J2.Pair400
