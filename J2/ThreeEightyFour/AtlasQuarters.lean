module

public import J2.ThreeEightyFour.AtlasDozen
import J2.Residue.ReadZoom
import J2.Residue.Shifts

/-! # The four remaining lists of orbits and their first moment -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Atlas
open Polynomial Residue Cover Cluster Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V R G W : Plane K} {f L : K[X]} {a b c J z w v : K} {i j k m n r s : ℕ}

def squareList : List (List ℕ) := [[2,1,1,1,1],[2,2,1,1],[2,2,2],[4,2]]

theorem Remaining.quarters (h : Remaining P Q f a b J) :
    ∃ (l : List ℕ) (U V H : Plane K) (L : K[X]), l ∈ squareList ∧
      Fork (center a P) (center a Q) U V H L ⟨5,4,8,7,0,l⟩ := by
  obtain ⟨w,U,V,H,L,hw,g⟩ := h.fork
  simp only [ramified,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact (no_pair g h.moment).elim
  · exact ⟨_,_,_,_,_,by decide,g⟩
  · exact ⟨_,_,_,_,_,by decide,g⟩
  · exact ⟨_,_,_,_,_,by decide,g⟩
  · exact ⟨_,_,_,_,_,by decide,g⟩

abbrev FourFork (P Q U V H : Plane K) (L : K[X]) (l : List ℕ) :=
  Fork P Q U V H L ⟨5,4,8,7,0,l⟩

omit [CharZero K] in
theorem first_site {l : List ℕ} (h : Remaining P Q f a b J)
    (d : FourFork (center a P) (center a Q) U V H L l) :
    AtIndex (focus 5 4 48 U) (focus 5 4 72 V) 48 2048 11 0 := by
  have ht := h.moment.shifts (by decide) d.path
  exact ht.zoom_to (by decide) d.tie.ap d.tie.bp d.tie.first
    (zoom_eq (m := 360) d.tie.second) rfl (by decide)

end J2.ThreeEightyFour.Atlas
