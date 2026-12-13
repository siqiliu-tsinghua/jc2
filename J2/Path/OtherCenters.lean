module

public import J2.Path.Later

/-! # Reapplying the proved filters at all heavy places of one horizontal row -/

@[expose] public section
noncomputable section
namespace J2

namespace Sieve

def sites (table : List Track) (r s A b : ℕ) : List (Edge × Route) :=
  (table.filter fun t =>
    decide (t.candidate.g = A+b ∧ t.candidate.shape.r = r ∧ t.candidate.shape.s = s ∧
      t.height = b)).map fun t => (t.candidate.shape.edge,t.route)

end Sieve
open Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q T H : Plane K} {z t : K}
    {r s A b M B u v D c k lo hi : ℕ} {path : Route} {l : List ℕ}

theorem Routed.remaining_mem (g : Routed P Q H z r s A b M B u v D c k path)
    (hm : track r s A b M B u v D c k path l ∈ closedTracks lo hi) :
    track r s A b M B u v D c k path l ∈ remaining lo hi := by
  let w := track r s A b M B u v D c k path l
  have hk : w.known ≠ true := by
    intro hx
    simp only [w,track,Track.known,Nat.add_sub_cancel] at hx
    exact known_excludes g.toBranch hx
  obtain ⟨a,ha,hx⟩ := g.axis
  have hh : a ∈ w.axisMarks := by
    simp only [w,track,Track.axisMarks,Track.marks,Nat.add_sub_cancel,List.mem_filter]
    exact ⟨ha,hx⟩
  have hn : w.axisMarks ≠ [] := List.ne_nil_of_mem hh
  refine List.mem_filter.mpr ⟨hm,?_⟩
  change (!w.known && !w.axisMarks.isEmpty) = true
  simp [hk,hn]

/-- Use the proved exclusions after translating to a second heavy centre. -/
theorem Horizontal.site (h : Horizontal P Q T r s A b)
    (ht : b < (row T).rootMultiplicity t) (hl : lo ≤ s*(A+b)) (hh : s*(A+b) ≤ hi) :
    ∃ (H : Plane K) (z : K) (M B u v D c k : ℕ) (path : Route),
      Routed (translateX t P) (translateX t Q) H z r s A b M B u v D c k path ∧
      path.endpoint = (row T).rootMultiplicity t ∧
      (Sieve.Edge.mk M B u v D c k,path) ∈ sites (remaining lo hi) r s A b := by
  obtain ⟨H,z,M,B,u,v,D,c,k,path,g,he,hm⟩ := h.routed ht hl hh
  exact ⟨H,z,M,B,u,v,D,c,k,path,g,he,List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨g.remaining_mem hm,decide_eq_true ⟨rfl,rfl,rfl,rfl⟩⟩,rfl⟩⟩

end J2
