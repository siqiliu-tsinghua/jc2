module

public import J2.Eightfold.Screen
public import J2.Path.UniqueCenter

/-! # Preserving the horizontal multiplicities when selecting another centre -/

@[expose] public section
noncomputable section
namespace J2
open Polynomial

open Sieve Opposite

def Sieve.rowSites (table : List Track) (r s A b m : ℕ) : List (Edge × Route) :=
  sites (table.filter fun t => decide (m ∈ t.horizontal)) r s A b

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q T : Plane K} {r s A b m lo hi : ℕ} {t : K}

/-- All heavy places on the same horizontal row retain the multiplicity
of a specified centre, even after translating the chosen place to zero. -/
theorem Horizontal.row_site (h : Horizontal P Q T r s A b)
    (hc : Centered P Q r s A b m) (hm : 0 < m)
    (ht : b < (row T).rootMultiplicity t) (hl : lo ≤ s*(A+b)) (hh : s*(A+b) ≤ hi) :
    ∃ (H : Plane K) (z : K) (M B u v D c k : ℕ) (path : Route),
      Routed (translateX t P) (translateX t Q) H z r s A b M B u v D c k path ∧
      path.endpoint = (row T).rootMultiplicity t ∧
      (Sieve.Edge.mk M B u v D c k,path) ∈ rowSites (afterNine lo hi) r s A b m := by
  obtain ⟨H,z,M,B,u,v,D,c,k,path,g,he,hg⟩ := h.routed ht hl hh
  have ha := g.remaining_mem hg
  have hz : m ∈ masses (row T) := by
    rw [← h.order_zero hc] at hm ⊢
    exact (masses_mem _).mpr ⟨0,(GD.root_mem h.ne).mpr hm,rfl⟩
  refine ⟨H,z,M,B,u,v,D,c,k,path,g,he,List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ha,?_⟩,decide_eq_true hz⟩,
      decide_eq_true ⟨rfl,rfl,rfl,rfl⟩⟩,rfl⟩⟩
  rw [Bool.not_eq_true',← Bool.not_eq_true]
  intro hn
  simp only [Track.nine,track,Nat.add_sub_cancel] at hn
  exact nine_excludes g.centered.toNormal hn

end J2
